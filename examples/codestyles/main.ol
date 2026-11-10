// ../../codestyles.ol checks this file and every local module it uses.
// The text stays in the copy module; the template states its semantic role.
use "copy/en/settings.ol".

page {
  <main>
    <h1 data-copy="heading">{copy_settings_title()}</h1>
    <p data-copy="explanation">{copy_settings_downloads()}</p>
    <label>{copy_settings_folder_label()}<input name="folder" aria-label={copy_settings_folder_label()}></label>
    <button>{copy_settings_save()}</button>
  </main>
}
