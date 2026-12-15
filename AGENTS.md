# Research delegation

When a task calls for research, the coordinating agent delegates the investigation to the project’s `researcher` role. Select the named role when the client supports it. On a client that exposes only task and model fields, read [.codex/agents/researcher.toml](.codex/agents/researcher.toml), copy its complete `developer_instructions` value verbatim into the worker’s task, then append the specific question, context, and constraints. If the coordinator cannot pass the text verbatim, instruct the assigned worker to open that same file and apply its entire `developer_instructions` value before starting. The worker carries out the brief directly.

For the Rokicki research program, retain the explicit model assignments, concurrency limits, and independent review in [the program](research/PROGRAM.md). A paused goal resumes only on the user’s instruction.

## Keeping research agents current

On assignment or resumption read the [shared research context](research/AGENT-CONTEXT.md) and follow its links to the current evidence and declarations. Work in Lean first on mathematics. Stage a compact statement and attempt the proof before developing prose. At each result or correction, update the evidence index and affected context or role links, then brief the coordinator and affected active workers. Independent review covers the actual artifacts at the reported pin.
