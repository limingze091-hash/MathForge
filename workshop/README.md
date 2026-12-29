# Contributor workshop

## Bring a draft to the workshop

Use the button or QR code in [the invitation](../MathForge-Invitation.pdf) to open the live workshop. For a research contribution, choose **Write an explanation**, then **Draft options** and **Import JSON** if you started elsewhere. Preview the note. Sign in, check what you are willing to publish and send it for review. Use **My Notebook** and **My research submissions** to check progress. Authors and the site editor can read pending work. Public notes are selected for discussion. Review does not certify mathematical correctness.

A guided lesson uses a separate template and queue. Choose **Contribute**, then **Open lesson editor**. Use **Examples & files** to import a lesson draft. A research note and a lesson use different JSON formats.

## Run the code

The static site in the parent folder works with no server. Keep the shared assets in `public/` and `../site/` synchronized, including `atlas.css`, `atlas.js`, `journal.js` and `journey.js`. The live and static HTML entry points differ because only the live edition uses authenticated APIs. For development of the hosted edition, use Node 24 from this directory.

- Run `node lab/build-open.mjs` to rebuild `public/openlab.js`. Copy that file into `../site/` when updating the static edition. Both editions use the same integer rank implementation.
- Run `node tests/openlab.mjs`, `node tests/community.mjs` and `node tests/router.mjs`. The first two create isolated in-memory SQLite databases. The tests exercise visitor, author, other reader and editor access.
- The web entry in `app/route.ts` assembles the live page using raw text imports and JSON. Use a compatible bundler. Serve files in `public/`, plus `favicon.svg` and `proof/` from `../site/`. Only the live page calls the APIs.
- Apply the two SQL migrations in numeric order to a fresh D1-compatible database. Schema sources are in `db/schema.ts`. The two tables are independent.
- Mount the handler exported by `createRouter` in `router.mjs` on GET and POST for `/api/studio` and `/api/research`. It calls the same lesson and research handlers used on the live site. Supply the database binding, server identity lookup, private editor email and login path builder. See `tests/router.mjs` for the function signatures.
- The identity callback must verify the session on the server and return a stable userId with a verified email or null for a guest. Configure the host to return to the specified route after sign-in. Keep identity and editor access outside the client. No provider accounts, private credentials, deployment configuration or live student data are included.
