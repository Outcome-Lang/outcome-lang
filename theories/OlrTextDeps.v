(** Relational equivalences behind olr.ol's text-dependency factoring.
    These prove the set-valued query rewrites, not the OL elaborator or
    native printer. The renderer's checked invariants and replay tests
    separately cover its concrete program and host integration. *)
From Stdlib Require Import Logic.

Section Presence.
  Context {Key Text : Type}.
  Variable etext : Key -> Text -> Prop.
  Definition has_text (key : Key) := exists text, etext key text.

  Theorem text_presence : forall key,
    (exists text, etext key text) <-> has_text key.
  Proof. intros key. split; exact (fun H => H). Qed.

  Theorem text_absence : forall key,
    (~ exists text, etext key text) <-> ~ has_text key.
  Proof. intros key. split; exact (fun H => H). Qed.
End Presence.

Section ForcedBreak.
  Context {Box Text : Type}.
  Variable one_child inline text_box : Box -> Prop.
  Variable parent : Box -> Box -> Prop.
  Variable btxt0 : Box -> Text -> Prop.
  Variable has_break : Text -> Prop.
  Definition forced_text box text := btxt0 box text /\ has_break text.
  Definition original_sbrk box text :=
    one_child box /\ exists child,
      parent child box /\ text_box child /\ btxt0 child text /\
      has_break text /\ inline box.
  Definition factored_sbrk box text :=
    one_child box /\ exists child,
      parent child box /\ text_box child /\ forced_text child text /\ inline box.

  Theorem forced_break_factoring : forall box text,
    original_sbrk box text <-> factored_sbrk box text.
  Proof. unfold original_sbrk, factored_sbrk, forced_text. firstorder. Qed.
End ForcedBreak.

Section Glyphs.
  Context {Cell Font Glyph Width : Type}.
  Variable tg : Cell -> Glyph -> Font -> Prop.
  Variable gl : Font -> Glyph -> Width -> Prop.
  Variable fallback : Width.
  Definition used_glyph font glyph := exists cell, tg cell glyph font.
  Definition resolved_width font glyph width :=
    gl font glyph width \/ (width = fallback /\ ~ exists w, gl font glyph w).
  Definition glyph_width font glyph width :=
    used_glyph font glyph /\ resolved_width font glyph width.
  Definition original_gw cell glyph width :=
    exists font, tg cell glyph font /\ resolved_width font glyph width.
  Definition factored_gw cell glyph width :=
    exists font, tg cell glyph font /\ glyph_width font glyph width.

  (** No uniqueness assumption on fonts or measured widths is needed. *)
  Theorem glyph_width_factoring : forall cell glyph width,
    original_gw cell glyph width <-> factored_gw cell glyph width.
  Proof. unfold original_gw, factored_gw, glyph_width, used_glyph. firstorder. Qed.

  Theorem missing_glyph_factoring : forall font glyph,
    (exists cell, tg cell glyph font /\ ~ exists w, gl font glyph w) <->
    (used_glyph font glyph /\ ~ exists w, gl font glyph w).
  Proof. unfold used_glyph. firstorder. Qed.
End Glyphs.

Section IntrinsicMetrics.
  Context {Box Text Metrics Result : Type}.
  Variable btxt : Box -> Text -> Prop.
  Variable project : Text -> Metrics.
  Variable consume : Metrics -> Result.
  Definition intrinsic_text box metrics :=
    exists text, btxt box text /\ metrics = project text.

  (** A set-valued consumer that reads only the projected metrics can read
      their shared relation instead. This also covers multiple text rows
      with the same metrics: no uniqueness premise is required. In olr,
      intrinsic_text_t contains exactly total, min and lh; own_sizes only
      reads these fields, and add_kid reads no text field. *)
  Theorem intrinsic_query_factoring : forall box result,
    (exists text, btxt box text /\ result = consume (project text)) <->
    (exists metrics, intrinsic_text box metrics /\ result = consume metrics).
  Proof.
    intros box result. split.
    - intros [text [H E]]. exists (project text). split; [|exact E].
      exists text. split; [exact H|reflexivity].
    - intros [metrics [[text [H E]] R]]. subst metrics.
      exists text. split; assumption.
  Qed.
End IntrinsicMetrics.

Print Assumptions text_presence.
Print Assumptions text_absence.
Print Assumptions forced_break_factoring.
Print Assumptions glyph_width_factoring.
Print Assumptions missing_glyph_factoring.
Print Assumptions intrinsic_query_factoring.
