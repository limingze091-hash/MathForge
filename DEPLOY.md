# MathForge deployment

Open MathForge.html for offline experiments. Use Node.js 24 and run node rooms/server.mjs for a local server with Rooms. See ROOMS.md for private configuration. The editorial workshop has separate hosting and authentication.

For the existing Vercel site, sign in to the account that owns mathforge-proof-lab. From this directory run the commands below using the Vercel CLI. Select the existing project in the correct team. Verify the project name before the production step. Preserve existing environment settings.

    npx vercel login
    npx vercel link
    npx vercel deploy
    npx vercel deploy --prod

The repository root contains vercel.json, site and api. Do not set the project root to site. Check #home, #patterns, #journal, #journal/proof, #journal/write, #research/challenge and #notebook on the preview before switching production. Research Rooms need the private storage settings in ROOMS.md. Never commit credentials, local databases or preview claim links.

For GitHub, use the included rooms/publish.sh from the project root with authenticated Git and Python 3. It checks the previous main commit, copies this release into a clean clone and pushes without force. It preserves the historical MathForge-GitHub-Ready.zip. If the branch moved, compare before merging. If uploading manually, upload the contents, including the .github directory, at the root in batches of fewer than 100 files. Keep nested paths intact.
