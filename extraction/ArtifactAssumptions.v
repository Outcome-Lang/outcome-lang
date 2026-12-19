(** Kept in the normal build so assumptions of the artifact certificate
    security theorems (single-tick AND carried cross-tick) are visible. *)
From OC Require Import ArtifactTranslation CarriedArtifactSound.
Print Assumptions artifact_translation_sound.
Print Assumptions artifact_translation_string_sound.
Print Assumptions carried_artifact_translation_sound.
Print Assumptions carried_artifact_translation_string_sound.
Print Assumptions carried_artifact_load_sound.
Print Assumptions carried_artifact_cross_tick_sound.
