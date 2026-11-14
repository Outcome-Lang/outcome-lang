// The gallery's page: three tabs, each drawn with typed tags.
//
//   Board     cards in three columns; the arrows move a card
//   Hosts     160 rows in a <List row-height=40> (the browser lays out and
//             paints only the rows in view), filters, and the host picked
//   Controls  a counter, a bar whose width the program computes, and a
//             colour picked by name
//
// All of the page's state is here, in the browser: which tab, where each
// card is, the filter, the host picked, the counter, the colour. A click is
// an event; the next state is derived from it.

// the one message to the server: a tab was opened
to server opened(tab: int).
opened(rid, k) :- click(rid, "tab", k), k >= 0, k <= 2.

// ---------- state ----------

state tab(t: int) { key (). }
init tab(0).

state card(id: int, title: str, col: int, tag: str) { key id. }
init card(1, "Typed tags in the template compiler", 2, "compiler").
init card(2, "ol run on native Windows", 2, "runtime").
init card(3, "Row windowing with content-visibility", 2, "renderer").
init card(4, "Checkbox and textarea tags", 0, "compiler").
init card(5, "Hover and focus colours as attributes", 0, "design").
init card(6, "Port the VS Code extension's parser", 0, "editor").
init card(7, "Styles for pages rendered over HTTP", 1, "runtime").
init card(8, "Move terminol's sidebar to typed tags", 1, "terminol").
init card(9, "A theme block for the colour names", 0, "design").

state host(id: int, name: str, region: str, status: str, load: int) { key id. }
init host(1, "search-001", "ap-east", "up", 22).
init host(2, "auth-002", "ap-south", "up", 15).
init host(3, "cache-003", "us-east", "up", 67).
init host(4, "web-004", "us-west", "up", 56).
init host(5, "api-005", "ap-south", "up", 57).
init host(6, "api-006", "ap-south", "up", 31).
init host(7, "cache-007", "us-east", "up", 9).
init host(8, "queue-008", "eu-north", "up", 20).
init host(9, "queue-009", "ap-south", "up", 18).
init host(10, "web-010", "ap-south", "slow", 75).
init host(11, "auth-011", "us-east", "up", 27).
init host(12, "api-012", "ap-south", "up", 11).
init host(13, "auth-013", "eu-north", "up", 57).
init host(14, "auth-014", "eu-west", "up", 61).
init host(15, "cache-015", "us-east", "up", 26).
init host(16, "auth-016", "ap-east", "up", 66).
init host(17, "web-017", "ap-south", "up", 12).
init host(18, "db-018", "eu-north", "up", 46).
init host(19, "auth-019", "eu-west", "up", 12).
init host(20, "edge-020", "us-east", "up", 66).
init host(21, "edge-021", "ap-east", "slow", 78).
init host(22, "queue-022", "ap-east", "up", 10).
init host(23, "queue-023", "ap-east", "up", 60).
init host(24, "api-024", "eu-north", "up", 47).
init host(25, "edge-025", "us-east", "up", 17).
init host(26, "db-026", "ap-east", "up", 39).
init host(27, "edge-027", "us-east", "up", 53).
init host(28, "queue-028", "us-west", "up", 54).
init host(29, "queue-029", "ap-east", "slow", 97).
init host(30, "search-030", "us-west", "up", 48).
init host(31, "db-031", "us-west", "up", 25).
init host(32, "edge-032", "ap-south", "up", 4).
init host(33, "api-033", "us-west", "up", 39).
init host(34, "auth-034", "us-west", "up", 50).
init host(35, "api-035", "eu-north", "up", 68).
init host(36, "search-036", "eu-north", "slow", 94).
init host(37, "edge-037", "ap-east", "up", 16).
init host(38, "web-038", "us-west", "up", 27).
init host(39, "auth-039", "ap-south", "up", 17).
init host(40, "db-040", "ap-south", "up", 3).
init host(41, "api-041", "us-east", "up", 49).
init host(42, "search-042", "us-west", "slow", 89).
init host(43, "auth-043", "eu-north", "up", 47).
init host(44, "edge-044", "eu-north", "up", 65).
init host(45, "db-045", "us-east", "up", 13).
init host(46, "edge-046", "ap-east", "up", 36).
init host(47, "cache-047", "ap-south", "up", 5).
init host(48, "queue-048", "ap-east", "up", 6).
init host(49, "queue-049", "ap-south", "slow", 92).
init host(50, "auth-050", "us-west", "up", 24).
init host(51, "auth-051", "ap-east", "up", 67).
init host(52, "cache-052", "eu-north", "up", 27).
init host(53, "cache-053", "ap-south", "up", 32).
init host(54, "api-054", "eu-west", "up", 6).
init host(55, "auth-055", "eu-north", "up", 27).
init host(56, "auth-056", "eu-west", "slow", 93).
init host(57, "cache-057", "eu-north", "up", 16).
init host(58, "edge-058", "ap-south", "up", 29).
init host(59, "api-059", "eu-north", "down", 0).
init host(60, "web-060", "ap-east", "slow", 81).
init host(61, "cache-061", "eu-north", "up", 52).
init host(62, "auth-062", "us-east", "slow", 83).
init host(63, "search-063", "eu-north", "slow", 93).
init host(64, "db-064", "us-west", "up", 13).
init host(65, "api-065", "us-west", "down", 0).
init host(66, "db-066", "ap-south", "up", 62).
init host(67, "auth-067", "us-west", "slow", 85).
init host(68, "api-068", "us-east", "up", 19).
init host(69, "db-069", "eu-north", "up", 16).
init host(70, "cache-070", "us-west", "down", 0).
init host(71, "queue-071", "ap-south", "up", 30).
init host(72, "queue-072", "ap-south", "up", 44).
init host(73, "api-073", "ap-east", "up", 19).
init host(74, "search-074", "ap-south", "up", 61).
init host(75, "api-075", "eu-north", "up", 22).
init host(76, "db-076", "us-west", "up", 3).
init host(77, "api-077", "eu-west", "up", 18).
init host(78, "web-078", "ap-south", "up", 64).
init host(79, "queue-079", "us-east", "up", 27).
init host(80, "edge-080", "ap-south", "up", 67).
init host(81, "edge-081", "eu-west", "up", 11).
init host(82, "cache-082", "ap-east", "up", 67).
init host(83, "edge-083", "ap-south", "up", 68).
init host(84, "queue-084", "ap-south", "down", 0).
init host(85, "edge-085", "us-west", "slow", 76).
init host(86, "edge-086", "eu-west", "up", 53).
init host(87, "search-087", "us-east", "up", 33).
init host(88, "web-088", "us-west", "up", 41).
init host(89, "auth-089", "us-west", "slow", 90).
init host(90, "edge-090", "us-west", "up", 20).
init host(91, "search-091", "eu-north", "up", 15).
init host(92, "db-092", "ap-east", "up", 31).
init host(93, "search-093", "eu-west", "up", 68).
init host(94, "auth-094", "us-east", "up", 48).
init host(95, "auth-095", "ap-south", "up", 5).
init host(96, "search-096", "eu-west", "up", 5).
init host(97, "web-097", "us-east", "up", 40).
init host(98, "cache-098", "us-east", "down", 0).
init host(99, "api-099", "us-west", "up", 37).
init host(100, "search-100", "ap-east", "up", 19).
init host(101, "search-101", "us-west", "slow", 78).
init host(102, "edge-102", "ap-east", "up", 68).
init host(103, "api-103", "ap-east", "up", 38).
init host(104, "queue-104", "us-east", "up", 12).
init host(105, "web-105", "ap-south", "up", 36).
init host(106, "queue-106", "us-east", "slow", 72).
init host(107, "search-107", "eu-west", "up", 46).
init host(108, "cache-108", "us-east", "up", 8).
init host(109, "queue-109", "us-east", "down", 0).
init host(110, "queue-110", "ap-south", "up", 42).
init host(111, "edge-111", "ap-south", "up", 40).
init host(112, "auth-112", "us-east", "up", 37).
init host(113, "api-113", "us-east", "down", 0).
init host(114, "cache-114", "ap-south", "up", 67).
init host(115, "web-115", "ap-east", "up", 60).
init host(116, "edge-116", "ap-south", "slow", 83).
init host(117, "queue-117", "ap-east", "slow", 82).
init host(118, "auth-118", "us-west", "up", 32).
init host(119, "db-119", "eu-north", "slow", 92).
init host(120, "api-120", "us-west", "down", 0).
init host(121, "search-121", "us-west", "up", 35).
init host(122, "queue-122", "ap-south", "up", 51).
init host(123, "api-123", "eu-north", "up", 40).
init host(124, "edge-124", "us-east", "up", 37).
init host(125, "auth-125", "us-west", "up", 45).
init host(126, "cache-126", "eu-west", "up", 42).
init host(127, "search-127", "us-east", "up", 45).
init host(128, "cache-128", "us-west", "up", 67).
init host(129, "web-129", "eu-west", "up", 3).
init host(130, "search-130", "ap-south", "slow", 74).
init host(131, "queue-131", "eu-west", "up", 5).
init host(132, "db-132", "ap-east", "up", 13).
init host(133, "search-133", "eu-west", "slow", 95).
init host(134, "db-134", "eu-west", "up", 66).
init host(135, "api-135", "ap-east", "up", 21).
init host(136, "search-136", "ap-east", "slow", 90).
init host(137, "db-137", "ap-south", "up", 67).
init host(138, "cache-138", "us-east", "up", 5).
init host(139, "auth-139", "us-east", "up", 20).
init host(140, "api-140", "ap-east", "up", 60).
init host(141, "edge-141", "eu-west", "up", 34).
init host(142, "web-142", "ap-east", "up", 11).
init host(143, "queue-143", "us-east", "up", 63).
init host(144, "cache-144", "us-west", "slow", 77).
init host(145, "edge-145", "eu-north", "up", 61).
init host(146, "api-146", "ap-south", "up", 39).
init host(147, "web-147", "ap-south", "up", 28).
init host(148, "queue-148", "ap-south", "up", 35).
init host(149, "edge-149", "us-east", "up", 4).
init host(150, "cache-150", "ap-east", "up", 15).
init host(151, "edge-151", "eu-north", "up", 39).
init host(152, "cache-152", "eu-west", "up", 18).
init host(153, "edge-153", "us-east", "down", 0).
init host(154, "edge-154", "eu-west", "up", 12).
init host(155, "web-155", "ap-south", "up", 29).
init host(156, "auth-156", "us-west", "up", 36).
init host(157, "queue-157", "us-east", "up", 68).
init host(158, "edge-158", "eu-north", "up", 32).
init host(159, "api-159", "eu-north", "up", 23).
init host(160, "queue-160", "ap-east", "up", 54).

// the filters: each a name and the status it shows ("" shows every host)
state chip(k: int, name: str, status: str) { key k. }
init chip(0, "All", ""). init chip(1, "Up", "up"). init chip(2, "Slow", "slow"). init chip(3, "Down", "down").
state filter(k: int) { key (). }
init filter(0).
state picked(h: int) { key (). }
init picked(1).

state counter(n: int) { key (). }
init counter(42).
state swatch(k: int, color: str) { key k. }
init swatch(0, "accent"). init swatch(1, "ok"). init swatch(2, "warn"). init swatch(3, "danger"). init swatch(4, "muted").
state tint(k: int) { key (). }
init tint(0).

// ---------- what a click does ----------

// what was clicked this tick, one of each at most
view tab_now(t: int)
tab_now(max(k)) :- click(_, "tab", k), k >= 0, k <= 2.
next tab(k) :- tab_now(k).
next tab(t) :- tab(t), not tab_now(_).

// a card moves one column left or right, and stays on the board
view move(id: int, col: int)
move(i, c + 1) :- click(_, "right", i), card(i, _, c, _), c < 2.
move(i, c - 1) :- click(_, "left", i), card(i, _, c, _), c > 0.
view dest(id: int, col: int)
dest(i, max(c)) :- move(i, c).
next card(i, t, c2, g) :- card(i, t, _, g), dest(i, c2).
next card(i, t, c, g) :- card(i, t, c, g), not dest(i, _).

next host(i, n, r, s, l) :- host(i, n, r, s, l).
next chip(k, n, s) :- chip(k, n, s).
next swatch(k, c) :- swatch(k, c).

view filter_now(k: int)
filter_now(max(k)) :- click(_, "chip", k), chip(k, _, _).
next filter(k) :- filter_now(k).
next filter(k) :- filter(k), not filter_now(_).

view picked_now(h: int)
picked_now(max(h)) :- click(_, "host", h), host(id: h, ..).
next picked(h) :- picked_now(h).
next picked(h) :- picked(h), not picked_now(_).

// the counter's buttons: 0 takes one off, 1 adds one, 2 starts again
view op_now(o: int)
op_now(max(o)) :- click(_, "op", o), o >= 0, o <= 2.
next counter(n - 1) :- counter(n), op_now(0), n > 0.
next counter(n) :- counter(n), op_now(0), n <= 0.
next counter(n + 1) :- counter(n), op_now(1), n < 100.
next counter(n) :- counter(n), op_now(1), n >= 100.
next counter(0) :- counter(_), op_now(2).
next counter(n) :- counter(n), not op_now(_).

view tint_now(k: int)
tint_now(max(k)) :- click(_, "swatch", k), swatch(k, _).
next tint(k) :- tint_now(k).
next tint(k) :- tint(k), not tint_now(_).

// ---------- what the page shows ----------

view in_col(c: int, n: int)
in_col(c, count()) :- card(_, _, c, _).

// the hosts the filter shows
view shown(h: int)
shown(h) :- filter(k), chip(k, _, ""), host(id: h, ..).
shown(h) :- filter(k), chip(k, _, s), s != "", host(id: h, status: s, ..).
view shown_count(n: int)
shown_count(count()) :- shown(_).
view status_count(s: str, n: int)
status_count(s, count()) :- host(status: s, ..).

fn status_color(s: str) = if s == "up" then "ok" else if s == "slow" then "warn" else "danger".
fn load_color(l: int) = if l >= 85 then "danger" else if l >= 70 then "warn" else "accent".
fn tag_color(g: str) =
  if g == "compiler" then "accent" else if g == "runtime" then "ok" else if g == "design" then "warn"
  else if g == "renderer" then "danger" else "muted".

// ---------- the parts ----------

part tab-button(k: int, name: str) {
  {with tab(t)}
    <Button #tab[k] kind={if t == k then "primary" else "plain"} pad-x=14 pad-y=6 radius=8 weight=medium>{name}</Button>
  {/with}
}

part board-card(i: int) {
  {with card(i, t, c, g)}
    <Column #card[i] class=card gap=10 pad=12 bg=raised border=line radius=10>
      <Label #cardt[i] weight=medium>{t}</Label>
      <Row #cardr[i] gap=6 align=center>
        <Dot #cardd[i] color={tag_color(g)}/>
        <Label #cardg[i] size=12 color=muted grow=1>{g}</Label>
        <Button #left[i] kind=plain size=16 pad-x=6 color=muted disabled={c == 0} label="Move left">←</Button>
        <Button #right[i] kind=plain size=16 pad-x=6 color=muted disabled={c == 2} label="Move right">→</Button>
      </Row>
    </Column>
  {/with}
}

part board-column(c: int, name: str) {
  <Column #col[c] gap=10 pad=12 bg=surface border=line radius=14>
    <Row #colh[c] gap=8 align=center pad-x=2>
      <Label #coln[c] weight=bold grow=1>{name}</Label>
      <Label #colc[c] size=12 color=muted>
        {for in_col(c, n)}{show(n)}{/for}
        {for not in_col(c, _)}0{/for}
      </Label>
    </Row>
    {for card(i, _, c, _)}<board-card i={i}/>{/for}
  </Column>
}

part filter-chip(k: int) {
  {with chip(k, name, _), filter(f)}
    <Button #chip[k] kind={if f == k then "primary" else "plain"} pad-x=12 pad-y=4 radius=999 size=13 border=line>{name}</Button>
  {/with}
}

part host-row(h: int) {
  {with host(h, name, region, st, load)}
    <Row #host[h] class=hostrow gap=14 pad-x=14 align=center click>
      <Dot #hostd[h] color={status_color(st)}/>
      <Label #hostn[h] mono width=110 truncate>{name}</Label>
      <Label #hostr[h] size=12 color=muted width=80>{region}</Label>
      <Box #hostb[h] grow=1 height=6 bg=raised radius=3>
        <Box #hostf[h] width={load * 3} max-width=300 height=6 radius=3 bg={load_color(load)}/>
      </Box>
      <Label #hostl[h] size=12 mono width=44 align=end color=muted>{show(load)}%</Label>
    </Row>
  {/with}
}

part stat-line(name: str, s: str) {
  <Row gap=8 align=center>
    <Dot color={status_color(s)}/>
    <Label size=13 grow=1>{name}</Label>
    <Label size=13 mono color=muted>
      {for status_count(s, n)}{show(n)}{/for}
      {for not status_count(s, _)}0{/for}
    </Label>
  </Row>
}

// ---------- the page ----------

page {
  <Column height=fill pad=20 gap=18>
    <Row gap=8 align=center>
      <Column grow=1>
        <Label size=22 weight=bold>Typed tags</Label>
        <Label size=13 color=muted>a page drawn from facts, with no class names and no stylesheet for its layout</Label>
      </Column>
      <tab-button k={0} name="Board"/>
      <tab-button k={1} name="Hosts"/>
      <tab-button k={2} name="Controls"/>
    </Row>
    <Divider/>

    {with tab(0)}
      <Grid #board columns=3 gap=16 align=start>
        <board-column c={0} name="To do"/>
        <board-column c={1} name="Doing"/>
        <board-column c={2} name="Done"/>
      </Grid>
    {/with}

    {with tab(1)}
      <Row #hosts gap=16 grow=1 min-height=0>
        <Column #hostlist gap=10 grow=1 min-height=0>
          <Row #chips gap=8 align=center>
            {for chip(k, _, _)}<filter-chip k={k}/>{/for}
            <Spacer #chipgap/>
            <Label #shownn size=12 color=muted>
              {for shown_count(n)}{show(n)} of 160 hosts{/for}
              {for not shown_count(_)}no hosts{/for}
            </Label>
          </Row>
          <List #rows row-height=40 grow=1 bg=surface border=line radius=12>
            {for shown(h)}<host-row h={h}/>{/for}
          </List>
        </Column>
        <Column #side width=250 gap=14>
          <Column #pick gap=10 pad=16 bg=surface border=line radius=12>
            <Label #pickh size=12 color=muted>PICKED</Label>
            {with picked(h), host(h, name, region, st, load)}
              <Label #pickn size=18 weight=bold mono>{name}</Label>
              <Row #picks gap=8 align=center>
                <Dot #pickd size=10 color={status_color(st)}/>
                <Label #pickst grow=1>{st}</Label>
                <Label #pickr size=13 color=muted>{region}</Label>
              </Row>
              <Box #pickb height=8 bg=raised radius=4>
                <Box #pickf width={load * 2} height=8 radius=4 bg={load_color(load)}/>
              </Box>
              <Label #pickl size=13 color=muted>load {show(load)}%</Label>
            {/with}
          </Column>
          <Column #stats gap=10 pad=16 bg=surface border=line radius=12>
            <Label #statsh size=12 color=muted>FLEET</Label>
            <stat-line name="Up" s="up"/>
            <stat-line name="Slow" s="slow"/>
            <stat-line name="Down" s="down"/>
          </Column>
        </Column>
      </Row>
    {/with}

    {with tab(2)}
      <Grid #controls columns=2 gap=16 align=start>
        <Column #count gap=14 pad=20 bg=surface border=line radius=14>
          <Label #counth size=12 color=muted>A COUNTER</Label>
          {with counter(n)}
            <Row #countr gap=14 align=center>
              <Button #op[0] kind=plain size=22 width=40 height=40 radius=10 border=line align=center disabled={n == 0}>−</Button>
              <Label #countn size=44 weight=bold mono width=90 align=center>{show(n)}</Label>
              <Button #op[1] kind=plain size=22 width=40 height=40 radius=10 border=line align=center disabled={n == 100}>+</Button>
              <Spacer #countgap/>
              <Button #op[2] kind=danger>Reset</Button>
            </Row>
            <Box #countb height=10 bg=raised radius=5>
              <Box #countf width={n * 4} height=10 radius=5 bg={load_color(n)}/>
            </Box>
            <Label #countl size=13 color=muted>the bar's width is {show(n * 4)} pixels, computed by the program; its colour turns at 70 and 85</Label>
          {/with}
        </Column>
        <Column #tints gap=14 pad=20 bg=surface border=line radius=14>
          <Label #tintsh size=12 color=muted>A COLOUR BY NAME</Label>
          <Row #tintr gap=12 align=center>
            {for swatch(k, c)}
              <Button #swatch[k] kind=plain label={c}><Dot #swatchd[k] size=30 color={c}/></Button>
            {/for}
          </Row>
          {with tint(k), swatch(k, c)}
            <Row #tintp gap=12 align=center pad=14 radius=10 border={c}>
              <Dot #tintd size=12 color={c}/>
              <Label #tintn weight=medium grow=1>{c}</Label>
              <Label #tintv size=12 mono color={c}>--ol-{c}</Label>
            </Row>
          {/with}
          <Label #tintl size=13 color=muted>the name is a value in a fact; the tag picks the colour from its own table, so no text the program computes is written into a style</Label>
        </Column>
      </Grid>
    {/with}
  </Column>
}
