# The Glassbox Web: Zero-Sign-In, Proof-Carrying Pod Demo

> **One-sentence pitch:** Stop sending your life to strangers' servers — bring strangers' apps to your data inside a mathematically verified glass box, where every app knows who you are with **zero sign-in** and **physically cannot spy on, track, or corrupt you**.

---

## The Thesis (Why This Is a Different Web)

Every previous decentralized web (IPFS, Freenet, Nostr, ActivityPub, Solid, Ethereum) tried to decentralize **storage, routing, or consensus** — and then still forced users to run **untrusted imperative code** (JavaScript or opaque Wasm) on top of it.

That is why the web re-centralized around five gatekeepers. Regular people do not trust random web apps with their real identity, contacts, money, or notes — because in JavaScript, the moment an app can read your data *and* touch the network, it can silently steal everything. So every site forces you to create yet another account on *their* database, accept their cookie banner, and hope they don't sell your life or lock you in.

Outcome Lang (`ol`) unlocks the missing primitive: **code whose data flow, state invariants, and network egress are mechanically proved before a single instruction runs.**

Flip the web around that one primitive:

1. **Your identity and life live in one Personal Pod** (local relational facts in your browser, synced as encrypted blobs to any dumb storage, unlocked once via Passkey).
2. **Apps are tiny proof-carrying `ol` bundles that travel to your Pod** — zero logins, zero passwords, zero "Continue with Google."
3. **Every app splits cleanly into two mechanically enforced compartments:**
   * **A Zero-Egress Local Lens:** reads your identity, preferences, contacts, and blocklists directly from your Pod to personalize the UI — while the verified checker proves **`to net` is empty** and the sandboxed DOM renderer (`ol-dom.js`) blocks scripts, event handlers, and off-origin URLs/beacons. Not even a covert timing channel can leak a single bit.
   * **A Pod-Blind Network Core** *(only for social/multi-user apps)*: handles syncing with peers or commodity hosts, **physically cannot receive private Pod relations as inputs**, and only sends explicit user-confirmed actions signed with an auto-derived **pairwise Ed25519 persona** (so sites recognize you with zero sign-in, yet two sites cannot correlate you).

You never trust the developer. You never read a privacy policy. **The browser checks the math before the page renders.**

---

## The 60-Second Interactive Demo (One Browser Tab, Zero Backend)

Everything in this demo runs **100% client-side in a single static HTML page**, reusing the real in-browser Rocq-extracted compiler, verified checkers, and DOM renderer already built in [`docs/play/`](play/) (`olplay.bc.wasm.js`, `worker.js`, `ol-dom.js`).

### Screen Layout

```text
+----------------------------------+----------------------------------------------+
|  YOUR PERSONAL POD (Unlocked)    |  APP VIEWPORT: [Supper] [Townsquare] [+Evil] |
|  (IndexedDB / Live Fact Editor)  |                                              |
|                                  |  +----------------------------------------+  |
|  me                              |  | GLASSBOX CHECK: PASSED (18 ms)         |  |
|    name:  [ Maya              ]  |  |  Reads:   me.name, me.theme, diet      |  |
|    theme: [ dark v            ]  |  |  Hidden:  secret_note                  |  |
|                                  |  |  Network: NONE (proved zero egress)    |  |
|  diet                            |  |  Writes:  supper.* namespace only      |  |
|    [x] peanut-free               |  +----------------------------------------+  |
|    [ ] vegetarian                |                                              |
|                                  |  Good evening, Maya.                         |
|  muted                           |  Tonight's safe picks (peanut-free):         |
|    [x] crypto-bro-99             |   * Lemon Herb Pasta          [Save]         |
|                                  |   * Black Bean Tacos          [Save]         |
|  secret_note (PRIVATE)           |   (Pad Thai hidden -- contains peanuts)      |
|    "Bank PIN: 8492"              |                                              |
|                                  +----------------------------------------------+
|  Pairwise Keys (auto-derived)    |  LIVE WIRE INSPECTOR (Exact bytes leaving)   |
|    Supper:     none (offline)    |  [0 bytes sent]                              |
|    Townsquare: anon-7f3a         |  (When posting to Townsquare, shows ONLY     |
|                                  |   pairwise key + explicit reply + signature) |
+----------------------------------+----------------------------------------------+
```

---

### The 4 Acts (What the User Experiences)

#### Act 1 — Zero Sign-In, Instant Identity Across Two Unrelated Apps (15 seconds)
1. The user lands on the page. Their **Personal Pod** is already open on the left (`Maya`, `dark`, `peanut-free`, `muted: crypto-bro-99`, and a private `secret_note: "Bank PIN: 8492"`).
2. Click **Supper** (third-party meal-planner app).
   * **No login screen. No email. No cookie banner.**
   * The real in-browser `ol` checker verifies `supper.ol` in milliseconds and prints a plain-English **Glassbox Badge** derived directly from the checked core: reads `me.name`, `me.theme`, `diet`; **zero network egress**; isolated writes.
   * Supper immediately opens in dark mode, greets **"Good evening, Maya"**, and hides peanut dishes.
3. Click **Townsquare** (a completely independent community feed app).
   * Again: **zero sign-in**. It opens in dark mode, automatically hides posts from `crypto-bro-99`, and shows Maya’s automatic pairwise handle (`anon-7f3a` — unlinkable to Supper).
4. **The "Whoa" edit:** On the left Pod panel, change `Maya` → `Sam`, flip `dark` → `light`, or unmute `crypto-bro-99`.
   * **Both independent apps react immediately.** Neither app owns your profile; both are just live relational lenses over your Pod.

#### Act 2 — "Turn Evil" (The Jaw-Drop Moment — 20 seconds)
Click the red **"Turn Evil"** panel to inject three real, classic web attacks directly into the live `.ol` source and watch the real Rocq-extracted checker (`olplay.bc.wasm.js`) stop every one **before tick 0**:

1. **Attack 1 — Exfiltrate the Secret:**
   Try adding an outbound rule in `townsquare` (or adding a `to net` contract in `supper`) that copies `secret_note.text` into a network payload.
   * **Result:** Blocked before load by `Flow.v` / the compartment gate.
   * **Message shown:** *"Refused before running: `secret_note` is private to your Pod and cannot flow into any outbound network relation."*
   * **Wire Inspector:** `0 bytes sent.`

2. **Attack 2 — Cross-Site Fingerprinting / Covert Tracking:**
   Try declaring `input me(...)` or `input diet(...)` inside `townsquare_net.ol` (the Network Core) so the app can silently correlate your identity or encode your preferences into request timing.
   * **Result:** Refused at the **2-Compartment Loader**: Network Cores are forbidden from declaring private Pod input relations. Even an adversarial author cannot smuggle Pod data out through timing or packet lengths.

3. **Attack 3 — Break a Promise / Corrupt Your Pod:**
   Try removing the `author != blocked` guard in `townsquare_lens.ol` (violating `always remote_post(id, author, body) && pod_muted(blocked) && author != blocked.`) or writing an app rule that tries to delete `pod_me(...)` from your Pod.
   * **Result:** The muted-post bug is refused at compile time by `ol`'s verified `always` checker with a **concrete counterexample** (`pod_muted("crypto-bro-99")` + `remote_post(2, "crypto-bro-99", ...)`), and Pod write-namespace isolation rejects any non-app mutation outside `app_state.*`.

#### Act 3 — Safe Social Participation Without Logins or Tracking (15 seconds)
1. Switch back to the clean **Townsquare** app, type `"Bringing gluten-free pie!"`, and click **Post**.
2. That explicit click emits one user-confirmed intent fact (`submit_reply("Bringing gluten-free pie!")`) across the boundary from the **Local Lens** to the **Network Core**.
3. The **Live Wire Inspector** lights up with the *exact* payload leaving the device:
   ```json
   {
     "to": "relay://local-demo-room",
     "persona": "ed25519:pair_townsquare_7f3a",
     "reply": "Bringing gluten-free pie!",
     "sig": "9c4e...a10f"
   }
   ```
4. Highlight what is **provably absent** from the wire: `Maya`, `Bank PIN: 8492`, `peanut-free`, `crypto-bro-99`, and any identifier linking Townsquare to Supper.

#### Act 4 — One-Click Exit (10 seconds)
Click **Export Pod / Switch Relay**: the entire Pod + both apps' local state dumps as canonical facts (`Codec.v`) and restores cleanly in a fresh tab or against a different simulated relay — demonstrating zero platform lock-in.

---

## Architecture: How the Pieces Fit Together

```mermaid
flowchart LR
  subgraph Browser["User's Browser Tab (Trusted Pod Host)"]
    Pod["Personal Pod\n(me, diet, muted, secret_note)"]
    Keys["Pairwise Key Engine\nHKDF(master_seed, app_id)"]
    Check["In-Browser Verifier\nolplay.bc.wasm.js (demo)\n-> olverify (production)"]

    subgraph App1["App 1: Supper (Offline Lens)"]
      S_Lens["supper.ol\nto net = empty\nReads: me, diet"]
    end

    subgraph App2["App 2: Townsquare (2-Compartment)"]
      T_Lens["townsquare_lens.ol\nto net = empty\nReads: me, muted, remote_post"]
      T_Net["townsquare_net.ol\nPod reads = empty\nOnly receives explicit click intent"]
    end

    DOM["Sandboxed DOM Renderer\nol-dom.js (OL_SANDBOX=true)\nNo scripts / No off-origin URLs"]
    Wire["Live Wire Inspector\n(Simulated or Real Relay)"]
  end

  Pod -->|"read-only projection"| S_Lens
  Pod -->|"read-only projection"| T_Lens
  Check -.->|"verifies before tick 0"| S_Lens
  Check -.->|"verifies before tick 0"| T_Lens
  Check -.->|"verifies before tick 0"| T_Net
  T_Net -->|"share remote_post"| T_Lens
  T_Lens -->|"explicit user click only"| T_Net
  Keys -->|"signs outbound intent"| T_Net
  T_Net -->|"proved columns only"| Wire
  S_Lens --> DOM
  T_Lens --> DOM
```

### Why the Two-Compartment Split Is the Secret Sauce

`theories/Flow.v` proves **explicit column-level data flow**, not timing/branching side channels inside a single module that both reads secrets and talks to the network. By splitting networked apps into:

* **Local Lens** (`to net = ∅`, reads Pod + remote shared views, renders UI), and
* **Network Core** (`pod_inputs = ∅`, reads only remote sync + explicit user-confirmed intents),

you get **true information-theoretic non-interference** between private Pod data and the network — with zero runtime overhead and zero complex security-type annotations for app authors.

---

## Concrete `.ol` Program Sketches

The demo needs only ~120 lines of `ol` across three tiny files.

### 1. Shared Pod Vocabulary (`pod_schema.ol` — host-injected inputs)

```ol
// Projected read-only from the user's Personal Pod into Zero-Egress Lenses.
// Network Cores are strictly forbidden from declaring any `pod_*` input.
input pod_me(name: str, theme: str)
input pod_diet(allergen: str)      // e.g. "peanuts" (or "" for none)
input pod_muted(blocked: str)      // e.g. "crypto-bro-99" (or "" for none)
input pod_secret_note(text: str)
```

### 2. App 1 — `supper.ol` (Zero-Egress Personalized Meal Planner)

```ol
// Zero `to net` declarations -> proved zero network egress.
input pod_me(name: str, theme: str)
input pod_diet(allergen: str)
input click(kind: str, key: str)

state recipe(id: int, title: str, allergen: str) {
  key id.
  keep.
  init (1, "Lemon Herb Pasta", "none").
  init (2, "Peanut Pad Thai", "peanuts").
  init (3, "Black Bean Tacos", "none").
}

state saved(id: int) {
  key id.
  keep.
}

// Proved invariant: every shown recipe exists in state and never matches
// the user's declared allergen from their Pod.
view visible_recipe(id: int, title: str, allergen: str, blocked: str) {
  always recipe(id, title, allergen) && pod_diet(blocked) && allergen != blocked.
}
visible_recipe(id, title, allergen, blocked) :-
  recipe(id, title, allergen), pod_diet(blocked), allergen != blocked.

add saved(id) :- click("save", k), recipe(id, _, _), k == show(id).

page {
  {for pod_me(name, theme)}
    <main data-theme={theme}>
      <h1>{"Good evening, " ++ name}</h1>
      <ul>
        {for visible_recipe(id, title, _, _)}
          <li #row[id]>
            <span>{title}</span>
            <button #save[id]>Save</button>
          </li>
        {/for}
      </ul>
    </main>
  {/for}
}
```

### 3. App 2 — `townsquare_lens.ol` + `townsquare_net.ol` (Two-Compartment Social Feed)

**`townsquare_lens.ol` (Zero-Egress Local Lens — reads `pod_me` and `pod_muted`, cannot touch the network):**

```ol
input pod_me(name: str, theme: str)
input pod_muted(blocked: str)
input remote_post(id: int, author: str, body: str)
input submitted(kind: str, key: str)
input field(name: str, value: str)

// Proved invariant: every shown post comes from remote_post and is NEVER
// authored by the handle muted in the user's Pod.
view visible_post(id: int, author: str, body: str, blocked: str) {
  always remote_post(id, author, body) && pod_muted(blocked) && author != blocked.
}
visible_post(id, author, body, blocked) :-
  remote_post(id, author, body), pod_muted(blocked), author != blocked.

// Explicit user-confirmed intent handed to the Network Core on form submit.
output intent_post(body: str) {
  always body != "" && len(body) <= 280.
}
intent_post(b) :-
  submitted("composer", "post"), field("body", b), b != "", len(b) <= 280.
```

**`townsquare_net.ol` (Pod-Blind Network Core — declares NO `pod_*` inputs at all):**

```ol
input persona(handle: str)          // Host-derived pairwise handle (e.g. "anon-7f3a")
input intent_post(body: str)        // Only arrives on an explicit user click
input relay_post(id: int, author: str, body: str)

state feed(id: int, author: str, body: str) {
  key id.
  keep.
  init (1, "alice", "Saturday potluck starts at 5pm!").
  init (2, "crypto-bro-99", "BUY MY TOKEN NOW!!!").
}

// Only explicit intent + pairwise persona can ever reach the outbound wire.
output wire_publish(author: str, body: str) {
  always author != "" && body != "" && len(body) <= 280.
}
wire_publish(p, b) :- persona(p), intent_post(b), p != "", b != "", len(b) <= 280.
```

> **What happens on "Turn Evil":**
> * Add `input pod_secret_note(s: str)` and `wire_publish(p, s)` to `townsquare_net.ol` → **rejected immediately** by the Pod host's compartment check (`pod_*` inputs forbidden in Network Core) *and* by `Flow.v` egress contracts if merged into a single-module `to net` demo.
> * Delete `author != blocked` from `visible_post` in `townsquare_lens.ol` → **rejected immediately** by `ol`'s verified `always` checker with a concrete counterexample (`pod_muted("crypto-bro-99")`, `remote_post(2, "crypto-bro-99", ...)`).

---

## Honest Boundary: Demo Prototype vs. Production Glassbox Web

Be explicit about what the weekend browser demo proves *today* versus what production needs:

| Layer | Weekend Browser Demo (Today) | Production Glassbox Web |
|---|---|---|
| **Verification** | Runs the real Rocq-extracted compiler + checkers (`olplay.bc.wasm.js`) directly on `.ol` source inside a Web Worker. | Ships precompiled `.wasm` + `.olcert` artifacts verified offline by browser-compiled `olverify` (no source needed, ~ms cold verify, cached by contract SHA-256). |
| **Page Rendering** | `docs/play/ol-dom.js` with `OL_SANDBOX=true` (blocks `<script>`, event handlers, active/off-origin URLs). | Certify `page {}` primitives inside `ol-carried-proved-v1` (currently excluded from carried certificates) + `olr`-style input-routing proofs. |
| **Pod Identity & Keys** | Local IndexedDB + WebCrypto `HKDF` + Ed25519 pairwise signing in the demo tab. | Passkey (WebAuthn PRF) wrapped master seed + encrypted dumb-blob Pod sync + `ed25519_verify` inside `ol` core. |
| **Multi-User Relay** | In-tab simulated relay + BroadcastChannel (open two tabs to watch live cross-tab sync!). | Commodity untrusted micro-hosts (`ol` deterministic replay + fraud proofs) or `iroh`/WebRTC sync with proved CRDT/semilattice merges. |
| **Safety Guarantee Scope** | Guarantees zero exfiltration, no Pod corruption, no XSS/beacons, and proved rule invariants. | Same — and remains honest that math cannot stop another human from screenshotting a message you *intentionally* published to them. |

---

## Weekend Build Checklist (~1–2 Days Using Existing Repo Assets)

1. **Create `docs/pod-demo/index.html` + `pod-host.js`** (~250 lines of vanilla JS) importing existing [`docs/play/worker.js`](play/worker.js) and [`docs/assets/ol-dom.js`](assets/ol-dom.js) (which `docs/build.sh` copies to `docs/play/`) with `OL_SANDBOX = true`.
2. **Add a tiny manifest inspector in `worker.js`:** expose each compiled program’s declared `inputs`, `outputs`, `to net` contracts, and proved `always` claims so `pod-host.js` can automatically enforce:
   * **Lens rule:** `to_net.length === 0`, allowed `pod_*` inputs only, writes scoped to `app:<id>.*`.
   * **Net rule:** `pod_*` inputs forbidden, outbound wire logged verbatim in the **Live Wire Inspector**.
3. **Wire the Glassbox Badge directly to the verified check output** (never hardcoded strings — editing any `.ol` file live updates or revokes the badge in real time).
4. **Add the 3 "Turn Evil" buttons** (Secret Exfiltration, Cross-App Tracking, Break Muted-User Promise) that patch the live `.ol` source and trigger a real re-check so viewers watch the verifier slam the door shut.
5. **Add a "Second Tab" sync test via `BroadcastChannel`** so posting in Tab 1 (as `Maya` / `anon-7f3a`) shows up live in Tab 2 — proving the full social loop works with zero server and zero sign-in.
