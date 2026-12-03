# Native command quota in Minecraft Java 26.3

The bound is the number of native command-quota units consumed by the declaration in
the current function callback. The compiler prices its own stores, conditions, function
entries and macro calls separately. A declaration recorded as open has `cost := none`;
it remains usable in synchronous entries. Cost 1 describes an executor, not its tick duration.

The [pinned server](../minecraft-26.3.lock.json) supplies the command handlers for this audit.
The classification follows their calls into world
and player updates, and the function queue. In particular `AdvancementRewards.grant`
can execute a reward function, and the enchantment effect `RunFunction` can enqueue a
datapack function. Rewards may also be reached indirectly through criteria triggered by
inventory changes, effects, kills, summoned entities, riding or dimension changes.
Arbitrary loot modifiers, block placement and structure generation depend on world data.
World-rule, clock, attribute and connection-management operations with open side effects
are classified conservatively. For example, the de-op handler calls
`MinecraftServer.kickUnlistedPlayers` when permissions change. Storage writes are distinct from writes to arbitrary block
entities or living entities. The storage receiver is fixed in the bounded command template.

## Catalog inventory

Each entry names the source declaration, including separate argument routes to the same
native command. A dash denotes an empty category. The core module includes three typed
storage destinations. This inventory covers 179 declarations.

### [Declarations](../Oria/Std/Command/Declarations.lean)

- One unit: `tagAdd`, `tagRemove`, `tagList`, `titleShow`, `titleClear`, `titleReset`, `titleTimes`, `soundPlay`, `soundStop`, `soundStopChannel`, `soundStopAny`, `soundStopOne`, `scoreGet`, `scoreSet`, `scoreOperation`, `objectiveAdd`, `objectiveRemove`, `scoreReset`, `scoreResetAll`, `scoreEnable`, `triggerRun`, `triggerAdd`, `triggerSet`, `randomValue`, `randomValueSequence`, `randomRoll`, `randomRollSequence`, `randomReset`, `randomResetSeed`, `tellraw`, `dataGet`, `dataGetPath`, `dataGetScaled`, `compute`, `computeScaled`, `dialogShow`, `dialogClear`, `dataMergeStorage`, `dataRemoveStorage`, `dataModifyStorage`.
- Open: `kill`, `summonHere`, `summonAt`, `summonData`, `effectGive`, `effectGiveFor`, `effectClear`, `effectClearOne`, `teleport`, `teleportOriented`, `teleportEntity`, `dataMerge`, `dataRemove`, `dataModify`.

### [Management](../Oria/Std/Command/Declarations/Management.lean)

- One unit: `barAdd`, `barRemove`, `barList`, `barGet`, `barSet`, `teamAdd`, `teamAddNamed`, `teamRemove`, `teamEmpty`, `teamList`, `teamMembers`, `teamJoin`, `teamLeave`, `teamModify`.
- Open: —.

### [Player](../Oria/Std/Command/Declarations/Player.lean)

- One unit: `experienceAdd`, `experienceSet`, `experienceQuery`, `recipeTake`, `advancementRevoke`.
- Open: `gameMode`, `defaultGameMode`, `recipeGive`, `enchant`, `damage`, `damageFrom`, `advancementGrant`.

### [Server](../Oria/Std/Command/Declarations/Server.lean)

- One unit: `packList`, `packListAvailable`, `packListEnabled`, `tick`, `whitelistOff`, `whitelistList`, `whitelistAdd`, `banList`, `banListPlayers`, `banListIps`, `pardonPlayers`, `pardonIp`, `op`, `idleTimeout`.
- Open: `kick`, `kickReason`, `transfer`, `whitelistOn`, `whitelistReload`, `whitelistRemove`, `banPlayers`, `banPlayersReason`, `banIp`, `banIpReason`, `deop`.

### [Utility](../Oria/Std/Command/Declarations/Utility.lean)

- One unit: `locateStructure`, `locateBiome`, `locatePoi`, `chatSay`, `chatTell`, `chatTeam`, `chatMe`, `onlinePlayers`, `onlinePlayersUuids`, `worldSeed`, `serverVersion`, `scoreAdd`, `scoreRemove`.
- Open: —.

### [Content](../Oria/Std/Command/Declarations/Content.lean)

- One unit: —.
- Open: `giveItems`, `clearItems`, `clearItemsLimit`, `transferItems`, `modifyItems`, `lootItems`, `setBlock`, `fillBlocks`, `cloneBlocks`.

### [Control](../Oria/Std/Command/Declarations/Control.lean)

- One unit: `ruleGet`, `spawnpoint`, `worldSpawn`, `rotate`, `particle`, `swing`, `postAdd`, `postRemove`, `postClear`, `postList`, `objectiveSetDisplay`, `objectiveClearDisplay`, `objectiveModify`, `scoreDisplayName`, `scoreResetName`, `scoreNumberFormat`.
- Open: `ruleSet`, `attributeRun`, `forceload`, `spectate`, `spectateStop`, `rideMount`, `rideDismount`, `spread`.

### [Generation](../Oria/Std/Command/Declarations/Generation.lean)

- One unit: `fillBiome`, `fillBiomeFiltered`, `waypointList`, `waypointModify`, `stopwatchCreate`, `stopwatchQuery`, `stopwatchRestart`, `stopwatchRemove`.
- Open: `placeFeature`, `placeJigsaw`, `placeStructure`, `placeTemplate`.

### [World](../Oria/Std/Command/Declarations/World.lean)

- One unit: `weather`, `weatherFor`, `gameTime`, `difficultyGet`, `difficultySet`, `border`.
- Open: `clock`, `clockOf`.

### [Scoreboard](../Oria/Std/Command/Declarations/Scoreboard.lean)

- One unit: `objectiveList`, `scoreList`, `scoreListOf`, `scoreSetGroup`, `scoreResetGroup`, `scoreResetGroupAll`, `scoreEnableGroup`, `scoreOperationGroup`.
- Open: —.

The native task acceptance fixture exercises tellraw, bossbar and random in both
allocation modes. The compiler fixture injects an explicitly open custom declaration
and checks the path reported by the cost analysis.
