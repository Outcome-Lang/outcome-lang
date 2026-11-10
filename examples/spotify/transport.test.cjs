const test = require('node:test');
const assert = require('node:assert/strict');
const {entity, apiFacts, controlFrames, validUri, contextRow} = require('./transport.js');
const track = 'spotify:track:' + 'a'.repeat(22);
test('local playback uses Soloist protocol, including activation', () => {
  assert.deepEqual(controlFrames('play', track, {}), [
    {type:'command', command:'activate'}, {type:'command', command:'play', uri:track}
  ]);
  assert.deepEqual(controlFrames('toggle', '', {status:'playing'}), [{type:'command',command:'pause'}]);
});
test('repeat explicitly clears the other mode first', () => {
  assert.deepEqual(controlFrames('repeat', 'track', {}).map(x=>[x.command,x.enabled]), [['set_repeat_context',false],['set_repeat_track',true]]);
  assert.deepEqual(controlFrames('repeat', 'off', {}).map(x=>x.enabled), [false,false]);
});
test('seek and volume stay in range', () => {
  assert.equal(controlFrames('set_volume','200',{})[0].volume,100);
  assert.equal(controlFrames('seek','999',{item:{decorations:{playback:{duration_ms:50}}}})[0].position_ms,50);
  assert.equal(controlFrames('set_volume','-7',{})[0].volume,0);
});
test('URI input cannot become a network URL or arbitrary protocol command', () => {
  assert.ok(validUri(track));
  assert.throws(()=>controlFrames('play','https://bad.invalid',{}));
  assert.throws(()=>controlFrames('add_to_queue','spotify:album:'+'b'.repeat(22),{}));
  assert.throws(()=>controlFrames('delete_everything','',{}));
});
test('entity decoder prefers small cover, tolerates missing metadata', () => {
  const item = entity({uri:track,decorations:{identity:{name:'Song'},visual_identity:{cover:[
    {size:'large',url:'https://i.scdn.co/image/large'}, {size:'small',url:'https://i.scdn.co/image/small'}
  ]},creators:[{entity:{decorations:{identity:{name:'Artist'}}}}]}});
  assert.equal(item.cover,'https://i.scdn.co/image/small');
  assert.equal(item.artist,'Artist');
  assert.equal(entity({}).duration,0);
});
test('result decoder caps rows and sanitizes remote links/images', () => {
  const facts = apiFacts(42,{ok:true,kind:'page',step:50,more:true,items:Array.from({length:200},(_,n)=>({name:'Item '+n,cover:'javascript:alert(1)',url:'https://evil.invalid'}))});
  assert.equal(facts.api_item.length,50);
  assert.equal(facts.api_item[0][7],'');
  assert.equal(facts.api_item[0][9],'');
  assert.deepEqual(facts.api_page,[[42,true,50]]);
});
test('failed responses never populate library state', () => {
  assert.deepEqual(Object.keys(apiFacts(1,{ok:false,kind:'page',items:[{}]})),['api_done']);
});
test('Smart Shuffle reflects Spotify mode, separately from ordinary shuffle', () => {
  assert.deepEqual(contextRow({context:{uri:'spotify:user:listener:collection'}, options:{shuffle:true,modes:{context_enhancement:'NONE'}}}),
    ['spotify:user:listener:collection','Liked songs',false]);
  assert.equal(contextRow({options:{shuffle:true,modes:{context_enhancement:'RECOMMENDATION'}}})[2],true);
  assert.deepEqual(contextRow({}),['','',false]);
  assert.equal(contextRow({context:{uri:'spotify:playlist:'+'b'.repeat(22),decorations:{identity:{name:'Evening'}}}})[1],'Evening');
  assert.throws(()=>controlFrames('smart_shuffle','true',{}), /Unsupported/);
});
