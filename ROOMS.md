# MathForge Research Rooms

An English-language pilot for small, mentor-led mathematical investigations. The individual labs and the older editorial workshop continue to work independently. The live rooms have their own records and staff keys.

## Start a private session

1. Install Node.js 24. In the project directory run `node rooms/server.mjs`. No npm install is needed. Keep the terminal open. The generated staff key is temporary. Set a long random ROOM_ADMIN environment variable for repeat use.
2. Visit http://127.0.0.1:3000/rooms.html and select a topic. Enter the key under Faculty, open the workspace and create a room.
3. Open a separate browser profile for a student. Enter the ten-character invitation code and request admission. Admit the assigned alias on the mentor screen. Keep the mentor tab active. Localhost works on the same computer only.
4. Change the board and select Share this board. Other clients refresh every two seconds. A private preview stays local until shared. If another version wins, review it before resetting. Reset discards the local board. Copy any important draft text before leaving.
5. Record an observation. A second student can load its snapshot, change one variable and share a new experiment. Reply to the original observation with the comparison. Pin an important entry and label the unresolved proof step as a gap.
6. Export the JSON and download the plain-text report. A mentor can fork directly or import the archive from Faculty. A fork keeps the mathematical snapshots and branch links, resets identities and dates, and starts a private room. The report preserves the original timeline. Never import an unreviewed student archive into a classroom.

## Three seminars

| Question | Student investigation | What still needs proof |
|---|---|---|
| Why exactly six? | Toggle a nonempty 3 × 3 mask. The second mask is the upper-left singleton with weight 2²². Compare both ranks using exact integer elimination. | Explain the exceptional cases. A finite search gives no theorem for larger boards. |
| The Japanese Triangle | Move the single red dot in each of 2–12 rows. Dynamic programming computes the maximum along a downward path for that placement. | A guarantee requires an argument for every placement. |
| Square Quotient | Try positive integers up to 10,000. Compare the quotient with the other quadratic root when integral. | Prove that descent works, including boundary cases. |

Students can rotate between constructing examples, challenging a claim and checking proof steps. Groups of three to six are recommended. Two participants can rehearse. Six student seats include waiting applicants. There are no rankings or private messages. Formula entry supports Unicode notation. The notebook records arguments without certifying them in Lean.

## Hosting and controls

- For an existing Vercel project keep the repository root as the project root, use Node 24, the supplied vercel.json and the api directory. Configure ROOM_ADMIN, UPSTASH_REDIS_REST_URL and UPSTASH_REDIS_REST_TOKEN as private server variables. Use separate databases for preview and production. Redeploy, then repeat the admission test on two devices. Static hosting alone cannot synchronize rooms.
- A single persistent Node host can instead use ROOM_DB for an SQLite file outside the web root. Bind HOST only behind an HTTPS reverse proxy. Restrict staff devices. Keys are bearer credentials held in browser session storage. Use Back to lobby and close the tab after class.
- An administrator can issue one key per mentor with a school label. Mentors see their own rooms. Administrators can inspect or delete all rooms. Revoke compromised keys and pause or delete affected rooms. Labels are organizational, without school SSO or verified identities.
- PUBLIC_MATCH=1 allows mentors to list individual rooms in this deployment. Matching selects an available room on the chosen topic with a recent mentor heartbeat. Admission is manual. After 45 seconds without a heartbeat students cannot contribute. A report alerts the mentor. Remove text, mute or remove participants as appropriate. Removal invalidates that session only. Review new requests individually.
- ROOM_AI=1 plus OPENAI_API_KEY enables optional questions via the Responses API. ROOM_MODEL defaults to gpt-4.1-mini. Only topic, numeric board, computed result, mode and a fixed sample question are sent. Local prompts cover missing credentials, errors and limits. The room allows 30 remote attempts with a six-second cooldown. Questions may be misleading or reveal a hint. Verify them with a mentor.
- This is a supervised pilot. Before public use, provide edge rate limits, moderation coverage, student consent procedures and a retention policy. Avoid personal data. Rooms persist until deleted. Exports remain with their recipients. One shared state record holds at most 40 rooms, 180 entries per room and the last 300 activity events per room. Monitor provider payload and request limits. Keep groups small and delete old rooms. This design has no cross-deployment federation.

## Checks and publication

Run `node rooms/test.mjs` and `python3 -B check.py`. The adapter tests mock Redis REST and model responses. Verify real credentials separately. For the original MathForge repository only, run `bash rooms/publish.sh` with authenticated Git write access and a configured Git author. It checks the expected main commit, tests the release, stages the distribution in a temporary clone and pushes without force. If main changed, review the diff manually. The script does not configure hosting.
