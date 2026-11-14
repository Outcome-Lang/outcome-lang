// A page that uses the typed tags a desktop app needs: a theme, a dialog over
// the page, elements laid over others, text fields, hover states, icons.
//
// It keeps its own state, so the native host shows it alone:
//   olui examples/kit/kit_client.ol

to server seen(n: int).
seen(rid, n) :- click(rid, "open", n).

input edited(rid: int, kind: str, key: int, value: str, start: int, end: int)
input keydown(rid: int, kind: str, key: int, combo: str)

state dialog(on: bool) { key (). }
init dialog(false).
view opens(n: int)
opens(max(n)) :- click(_, "open", n).
view closes(n: int)
closes(max(n)) :- click(_, "scrim", n).
closes(max(n)) :- click(_, "cancel", n).
closes(max(n)) :- submitted(_, "form", n).
closes(max(n)) :- keydown(_, "name", n, "escape").
next dialog(true) :- opens(_), not closes(_).
next dialog(false) :- closes(_).
next dialog(d) :- dialog(d), not opens(_), not closes(_).

// the name the form last gave
state name(v: str) { key (). }
init name("nobody yet").
view named(rid: int)
named(max(rid)) :- submitted(rid, "form", _), field(rid, "name", v), v != "".
next name(v) :- named(rid), field(rid, "name", v).
next name(v) :- name(v), not named(_).

// what is being typed in the filter
state filter(v: str) { key (). }
init filter("").
view typed(rid: int)
typed(max(rid)) :- edited(rid, "filter", _, _, _, _).
next filter(v) :- typed(rid), edited(rid, "filter", _, v, _, _).
next filter(v) :- filter(v), not typed(_).

state item(id: int, label: str, path: str) { key id. }
init item(1, "outcome-lang", "C:/Users/someone/Documents/code/messin/outcome-lang").
init item(2, "terminol", "C:/Users/someone/Documents/code/repos/terminol").
init item(3, "a very long project name that will not fit in the row it is given", "C:/short").
next item(i, l, p) :- item(i, l, p).

view shown(id: int)
shown(i) :- item(i, l, _), filter(f), find(lower(l), lower(f), 0) >= 0.

fn ic_close() = "data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='1.6' stroke-linecap='round' stroke-linejoin='round'%3E%3Cpath d='M5 5l14 14M19 5L5 19'/%3E%3C/svg%3E".

part item-row(i: int) {
  {with item(i, l, p)}
    <Row #item[i] gap=10 pad=9 radius=10 align=center hover-bg=hover border=none hover-border=line hover-group>
      <Box #icon[i] width=30 height=30 radius=8 bg=accent-soft border=accent-line/>
      <Column #itext[i] grow=1>
        <Label #iname[i] weight=620 truncate>{l}</Label>
        <Label #ipath[i] size=11 color=faint mono truncate-start>{p}</Label>
      </Column>
      <Button #idel[i] kind=plain width=22 height=22 radius=6 color=faint hover-color=failed hover-bg=failed-soft reveal><Icon #idelic[i] src={ic_close()} size=11/></Button>
      <Overlay #badge[i] top=-4 left=30><Label #badgen[i] size=10 weight=700 mono bg=attention color=attention-ink pad-x=5 radius=9>{show(i)}</Label></Overlay>
    </Row>
  {/with}
}

page {
  <Theme window=#090b10 bg=#090b10 side=#0d1017 panel=#121620 hover=#1b2130 line=#1f2633 line2=#2a3242 text=#dfe4ec soft=#aab3c2
         dim=#7a8395 faint=#4b5365 accent=#f5c06f accent-ink=#1d1505 attention=#ff6b8b attention-ink=#2a0610 failed=#f2777a
         failed-soft=#f2777a1a accent-soft=#f5c06f29 accent-line=#f5c06f2e scrim=#0305099e
         muted=#7a8395 surface=#121620 raised=#171c28 on-accent=#1d1505/>
  <Row #shell height=fill color=text>
    <Column #side width=300 bg=side border-right=line pad=8 gap=2>
      <Row #head pad-x=10 pad-y=6 align=center>
        <Label #word size=10 weight=650 upper spacing=8 color=faint grow=1>Projects</Label>
        <Button #open[0] kind=plain pad-x=10 pad-y=5 radius=7 size=12 color=soft bg=panel border=line2 hover-bg=hover hover-color=text>New</Button>
      </Row>
      <Field #filter edit placeholder="Filter" bg=bg/>
      <Spacer #gap size=6/>
      {for shown(i)}<item-row i={i}/>{/for}
      <Spacer #fill/>
      <Label #foot size=11 color=faint pad=6 lines=2>{for name(v)}Last made: {v}. A footer long enough to need a second line, and then to be cut short where the two lines end.{/for}</Label>
    </Column>
    <Column #main grow=1 pad=24 gap=12>
      <Label #h size=22 weight=300>Kit</Label>
      <Label #p color=dim>Every element here is a typed tag; the page has no stylesheet.</Label>
      <Area #notes rows=4 width=420 placeholder="Notes: several lines" mono/>
      <Select #pick name="harness"><Option #o1 value="claude">Claude</Option><Option #o2 value="codex" selected>Codex</Option><Option #o3 value="shell">Shell</Option></Select>
      <Row #cards gap=12>
        <Column #c1 pad=14 gap=6 width=200 bg=panel border=line radius=12 shadow=medium><Label #c1t weight=650>A card</Label><Label #c1b size=12 color=dim>with a shadow under it</Label></Column>
        <Column #c2 pad=14 gap=6 width=200 bg=panel border-left=attention border-width=3 radius=4><Label #c2t weight=650>A stripe</Label><Label #c2b size=12 color=dim underline>on its left side</Label></Column>
        <Column #c3 pad=14 gap=6 width=200 border=line2 dashed radius=12 opacity=55><Label #c3t weight=650>Dashed</Label><Label #c3b size=12 color=dim strike>and half faded</Label></Column>
      </Row>
    </Column>
    {with dialog(true)}
      <Modal #scrim[0] scrim=scrim click align=center pad-top=110>
        <Column #box[0] click width=480 pad=18 gap=12 bg=panel border=line2 radius=13 shadow=large>
          <Label #dt size=15 weight=650>New project</Label>
          <Form #form[0] gap=10>
            <Field #name[0] name="name" placeholder="Its name" autofocus keys="escape"/>
            <Row #acts gap=8 justify=end>
              <Button #cancel[0] kind=plain pad-x=12 pad-y=6 radius=8 color=soft hover-bg=hover>Cancel</Button>
              <Button #make[0] kind=primary submit>Make it</Button>
            </Row>
          </Form>
        </Column>
      </Modal>
    {/with}
  </Row>
}
