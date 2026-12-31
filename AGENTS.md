Instructions for the development environment and building: [](docs/dev-env.md)

Work tracking:
* work items are kept in roadmap.md, not an issue tracker.
* do not refer to roadmap details such as the numbers or wording details in the code, docs, commit message or anywhere else
* when making changes to the roadmap, commit those as a separate commit with "roadmap:" prefix. When a commit
  resolves an item, the roadmap entry should be removed in that same commit without special mention.

Committing:
* commit semantic changes as one commit
* if changes are scoped to one submodule, prefix the commit message with the submodule name (e.g. "frontend: rework operator precedence" or "llvm: add optimization pass")
* keep commit messages concise (one ~50 chars max headline plus 2-3 more sentences)
* do not add "Co-Authored-By" or other markers
* if you want more reference, look at commits made before 734a6435b01d20b2a827ede925dd350dc7e2723f

Local Setup:
Find information on the local environment and tools in .local-setup.md.
