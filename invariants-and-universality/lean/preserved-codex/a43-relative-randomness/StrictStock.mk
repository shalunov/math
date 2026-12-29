build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean: 
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.Meta; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.Meta.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.Meta.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.General; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.General.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.General.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/FinLists.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.FinLists; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/FinLists.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.FinLists.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.FinLists.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InfLists.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.InfLists; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InfLists.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.InfLists.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.InfLists.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/MiscCat.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.MiscCat; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/MiscCat.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.MiscCat.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.MiscCat.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InvLimitNat.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.InvLimitNat; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InvLimitNat.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.InvLimitNat.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Basic.InvLimitNat.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Player.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Player; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Player.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Player.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Player.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/Trees.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.Trees; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/Trees.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.Trees.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.Trees.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Strategies.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/Trees.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Player.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Strategies; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Strategies.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Strategies.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Strategies.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeBody.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InfLists.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/Trees.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeBody; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeBody.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeBody.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeBody.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Games.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeBody.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Strategies.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Games; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Games.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Games.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.Games.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/LenTreeHom.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/Trees.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/MiscCat.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.LenTreeHom; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/LenTreeHom.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.LenTreeHom.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.LenTreeHom.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/BuildStrategies.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Games.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.BuildStrategies; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/BuildStrategies.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.BuildStrategies.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.BuildStrategies.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/BodyFunctor.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeBody.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/LenTreeHom.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.BodyFunctor; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/BodyFunctor.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.BodyFunctor.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.BodyFunctor.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/GaleStewart.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/BuildStrategies.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.GaleStewart; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/GaleStewart.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.GaleStewart.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Game.GaleStewart.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/PointedTrees.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/LenTreeHom.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/MiscCat.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.PointedTrees; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/PointedTrees.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.PointedTrees.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.PointedTrees.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/WinAsap.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/BuildStrategies.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.WinAsap; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/WinAsap.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.WinAsap.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.WinAsap.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/RestrictTree.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/LenTreeHom.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/MiscCat.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.RestrictTree; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/RestrictTree.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.RestrictTree.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.RestrictTree.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/CoveringClosedGame.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/FinLists.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/BuildStrategies.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/BodyFunctor.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/PointedTrees.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/RestrictTree.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/GaleStewart.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.CoveringClosedGame; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/CoveringClosedGame.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.CoveringClosedGame.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.CoveringClosedGame.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeLim.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/RestrictTree.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/FinLists.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InvLimitNat.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeLim; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeLim.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeLim.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeLim.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeExtensions.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeLim.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/PointedTrees.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/General.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeExtensions; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeExtensions.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeExtensions.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Tree.TreeExtensions.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BuildLevelwise.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/TreeExtensions.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Tree/BodyFunctor.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Strategies.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BuildLevelwise; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BuildLevelwise.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BuildLevelwise.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BuildLevelwise.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Covering.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BuildLevelwise.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/Games.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/MiscCat.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/GaleStewart.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Covering; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Covering.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Covering.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Covering.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/CoveringLim.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Covering.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InvLimitNat.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/Meta.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/MiscCat.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.CoveringLim; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/CoveringLim.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.CoveringLim.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.CoveringLim.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/PreLift.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/CoveringClosedGame.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/WinAsap.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BuildLevelwise.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.PreLift; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/PreLift.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.PreLift.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.PreLift.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/PreLift.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/CoveringClosedGame.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/WinAsap.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BuildLevelwise.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.PreLift; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/PreLift.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.PreLift.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.PreLift.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/Lift.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/PreLift.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/GaleStewart.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.Lift; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/Lift.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.Lift.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.Lift.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/Lift.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/PreLift.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/GaleStewart.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.Lift; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/Lift.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.Lift.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.Lift.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/TreeLift.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/Lift.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.TreeLift; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/TreeLift.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.TreeLift.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.TreeLift.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/Strat.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/TreeLift.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Game/GaleStewart.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.Strat; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/Strat.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.Strat.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.Zero.Strat.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/Strat.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/Lift.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/Lift.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.Strat; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/Strat.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.Strat.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.One.Strat.log; exit 1; }
build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BorelDeterminacy.olean: build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/One/Strat.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/CoveringLim.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Basic/InvLimitNat.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/TreeLift.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/Zero/Strat.olean
	@mkdir -p $(@D); echo LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BorelDeterminacy.lean > logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy.log 2>&1 || { tail -40 logs/LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy.log; exit 1; }
build/JPCube.olean: 
	@mkdir -p $(@D); echo JPCube; lean -j2 -DwarningAsError=true -R stock -o $@ stock/JPCube.lean > logs/JPCube.log 2>&1 || { tail -40 logs/JPCube.log; exit 1; }
build/SharpRepairPhysicalAccount.olean: 
	@mkdir -p $(@D); echo SharpRepairPhysicalAccount; lean -j2 -DwarningAsError=true -R stock -o $@ stock/SharpRepairPhysicalAccount.lean > logs/SharpRepairPhysicalAccount.log 2>&1 || { tail -40 logs/SharpRepairPhysicalAccount.log; exit 1; }
build/Solution.olean: 
	@mkdir -p $(@D); echo Solution; lean -j2 -DwarningAsError=true -R stock -o $@ stock/Solution.lean > logs/Solution.log 2>&1 || { tail -40 logs/Solution.log; exit 1; }
build/QuotaFinite.olean: 
	@mkdir -p $(@D); echo QuotaFinite; lean -j2 -DwarningAsError=true -R stock -o $@ stock/QuotaFinite.lean > logs/QuotaFinite.log 2>&1 || { tail -40 logs/QuotaFinite.log; exit 1; }
build/LNInjectiveCover.olean: 
	@mkdir -p $(@D); echo LNInjectiveCover; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LNInjectiveCover.lean > logs/LNInjectiveCover.log 2>&1 || { tail -40 logs/LNInjectiveCover.log; exit 1; }
build/SharpRepairFrontierSharp.olean: build/SharpRepairPhysicalAccount.olean
	@mkdir -p $(@D); echo SharpRepairFrontierSharp; lean -j2 -DwarningAsError=true -R stock -o $@ stock/SharpRepairFrontierSharp.lean > logs/SharpRepairFrontierSharp.log 2>&1 || { tail -40 logs/SharpRepairFrontierSharp.log; exit 1; }
build/MeasureGeometry.olean: build/Solution.olean
	@mkdir -p $(@D); echo MeasureGeometry; lean -j2 -DwarningAsError=true -R stock -o $@ stock/MeasureGeometry.lean > logs/MeasureGeometry.log 2>&1 || { tail -40 logs/MeasureGeometry.log; exit 1; }
build/QuotaFeas.olean: build/QuotaFinite.olean
	@mkdir -p $(@D); echo QuotaFeas; lean -j2 -DwarningAsError=true -R stock -o $@ stock/QuotaFeas.lean > logs/QuotaFeas.log 2>&1 || { tail -40 logs/QuotaFeas.log; exit 1; }
build/LNGraphs.olean: build/LNInjectiveCover.olean
	@mkdir -p $(@D); echo LNGraphs; lean -j2 -DwarningAsError=true -R stock -o $@ stock/LNGraphs.lean > logs/LNGraphs.log 2>&1 || { tail -40 logs/LNGraphs.log; exit 1; }
build/SharpRepairFrontierFractional.olean: build/SharpRepairPhysicalAccount.olean build/SharpRepairFrontierSharp.olean build/SharpRepairPhysicalAccount.olean
	@mkdir -p $(@D); echo SharpRepairFrontierFractional; lean -j2 -DwarningAsError=true -R stock -o $@ stock/SharpRepairFrontierFractional.lean > logs/SharpRepairFrontierFractional.log 2>&1 || { tail -40 logs/SharpRepairFrontierFractional.log; exit 1; }
build/QuotaDual.olean: build/QuotaFeas.olean
	@mkdir -p $(@D); echo QuotaDual; lean -j2 -DwarningAsError=true -R stock -o $@ stock/QuotaDual.lean > logs/QuotaDual.log 2>&1 || { tail -40 logs/QuotaDual.log; exit 1; }
build/SharpRepairFrontierMaps.olean: build/SharpRepairPhysicalAccount.olean build/SharpRepairPhysicalAccount.olean build/SharpRepairFrontierFractional.olean build/SharpRepairFrontierSharp.olean build/SharpRepairFrontierSharp.olean
	@mkdir -p $(@D); echo SharpRepairFrontierMaps; lean -j2 -DwarningAsError=true -R stock -o $@ stock/SharpRepairFrontierMaps.lean > logs/SharpRepairFrontierMaps.log 2>&1 || { tail -40 logs/SharpRepairFrontierMaps.log; exit 1; }
build/PrintedRawComparisons842Aggregate.olean: build/JPCube.olean build/SharpRepairFrontierMaps.olean build/MeasureGeometry.olean
	@mkdir -p $(@D); echo PrintedRawComparisons842Aggregate; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedRawComparisons842Aggregate.lean > logs/PrintedRawComparisons842Aggregate.log 2>&1 || { tail -40 logs/PrintedRawComparisons842Aggregate.log; exit 1; }
build/PrintedClassHitTestIncidence843.olean: build/PrintedRawComparisons842Aggregate.olean
	@mkdir -p $(@D); echo PrintedClassHitTestIncidence843; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedClassHitTestIncidence843.lean > logs/PrintedClassHitTestIncidence843.log 2>&1 || { tail -40 logs/PrintedClassHitTestIncidence843.log; exit 1; }
build/PrintedLocalSelectionCategoryGeometry821.olean: build/PrintedRawComparisons842Aggregate.olean
	@mkdir -p $(@D); echo PrintedLocalSelectionCategoryGeometry821; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedLocalSelectionCategoryGeometry821.lean > logs/PrintedLocalSelectionCategoryGeometry821.log 2>&1 || { tail -40 logs/PrintedLocalSelectionCategoryGeometry821.log; exit 1; }
build/PrintedLargeSparseTreeGame843.olean: build/PrintedClassHitTestIncidence843.olean
	@mkdir -p $(@D); echo PrintedLargeSparseTreeGame843; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedLargeSparseTreeGame843.lean > logs/PrintedLargeSparseTreeGame843.log 2>&1 || { tail -40 logs/PrintedLargeSparseTreeGame843.log; exit 1; }
build/PrintedLocalSelectionCategory821.olean: build/PrintedLocalSelectionCategoryGeometry821.olean
	@mkdir -p $(@D); echo PrintedLocalSelectionCategory821; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedLocalSelectionCategory821.lean > logs/PrintedLocalSelectionCategory821.log 2>&1 || { tail -40 logs/PrintedLocalSelectionCategory821.log; exit 1; }
build/PrintedClassBoundingFull843.olean: build/PrintedLargeSparseTreeGame843.olean
	@mkdir -p $(@D); echo PrintedClassBoundingFull843; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedClassBoundingFull843.lean > logs/PrintedClassBoundingFull843.log 2>&1 || { tail -40 logs/PrintedClassBoundingFull843.log; exit 1; }
build/PrintedRawClopenLotteryPrices844.olean: build/PrintedClassBoundingFull843.olean build/QuotaDual.olean
	@mkdir -p $(@D); echo PrintedRawClopenLotteryPrices844; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedRawClopenLotteryPrices844.lean > logs/PrintedRawClopenLotteryPrices844.log 2>&1 || { tail -40 logs/PrintedRawClopenLotteryPrices844.log; exit 1; }
build/PrintedRawDyadicLotteryI844.olean: build/PrintedRawClopenLotteryPrices844.olean
	@mkdir -p $(@D); echo PrintedRawDyadicLotteryI844; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedRawDyadicLotteryI844.lean > logs/PrintedRawDyadicLotteryI844.log 2>&1 || { tail -40 logs/PrintedRawDyadicLotteryI844.log; exit 1; }
build/PrintedLocalSelectionMeasureGame821.olean: build/PrintedLocalSelectionCategoryGeometry821.olean build/PrintedRawClopenLotteryPrices844.olean
	@mkdir -p $(@D); echo PrintedLocalSelectionMeasureGame821; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedLocalSelectionMeasureGame821.lean > logs/PrintedLocalSelectionMeasureGame821.log 2>&1 || { tail -40 logs/PrintedLocalSelectionMeasureGame821.log; exit 1; }
build/PrintedRawMissingFairSplit841.olean: build/PrintedRawDyadicLotteryI844.olean
	@mkdir -p $(@D); echo PrintedRawMissingFairSplit841; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedRawMissingFairSplit841.lean > logs/PrintedRawMissingFairSplit841.log 2>&1 || { tail -40 logs/PrintedRawMissingFairSplit841.log; exit 1; }
build/PrintedLocalSelectionMeasureBans821.olean: build/PrintedLocalSelectionMeasureGame821.olean
	@mkdir -p $(@D); echo PrintedLocalSelectionMeasureBans821; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedLocalSelectionMeasureBans821.lean > logs/PrintedLocalSelectionMeasureBans821.log 2>&1 || { tail -40 logs/PrintedLocalSelectionMeasureBans821.log; exit 1; }
build/PrintedRawUltrafilterFlip845.olean: build/PrintedRawMissingFairSplit841.olean
	@mkdir -p $(@D); echo PrintedRawUltrafilterFlip845; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedRawUltrafilterFlip845.lean > logs/PrintedRawUltrafilterFlip845.log 2>&1 || { tail -40 logs/PrintedRawUltrafilterFlip845.log; exit 1; }
build/PrintedLocalSelectionMeasureCanonical821.olean: build/PrintedLocalSelectionMeasureBans821.olean build/PrintedRawMissingFairSplit841.olean
	@mkdir -p $(@D); echo PrintedLocalSelectionMeasureCanonical821; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedLocalSelectionMeasureCanonical821.lean > logs/PrintedLocalSelectionMeasureCanonical821.log 2>&1 || { tail -40 logs/PrintedLocalSelectionMeasureCanonical821.log; exit 1; }
build/IUYuRawConeABI8114.olean: build/PrintedRawMissingFairSplit841.olean
	@mkdir -p $(@D); echo IUYuRawConeABI8114; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuRawConeABI8114.lean > logs/IUYuRawConeABI8114.log 2>&1 || { tail -40 logs/IUYuRawConeABI8114.log; exit 1; }
build/PrintedLocalSelectionFull821.olean: build/PrintedLocalSelectionMeasureCanonical821.olean build/PrintedLocalSelectionCategory821.olean
	@mkdir -p $(@D); echo PrintedLocalSelectionFull821; lean -j2 -DwarningAsError=true -R stock -o $@ stock/PrintedLocalSelectionFull821.lean > logs/PrintedLocalSelectionFull821.log 2>&1 || { tail -40 logs/PrintedLocalSelectionFull821.log; exit 1; }
build/IUPrintedFiniteSupport871.olean: build/PrintedRawUltrafilterFlip845.olean build/PrintedLocalSelectionFull821.olean build/PrintedRawMissingFairSplit841.olean build/PrintedClassHitTestIncidence843.olean
	@mkdir -p $(@D); echo IUPrintedFiniteSupport871; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUPrintedFiniteSupport871.lean > logs/IUPrintedFiniteSupport871.log 2>&1 || { tail -40 logs/IUPrintedFiniteSupport871.log; exit 1; }
build/IU864RawRelativeOn871.olean: build/IUPrintedFiniteSupport871.olean
	@mkdir -p $(@D); echo IU864RawRelativeOn871; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU864RawRelativeOn871.lean > logs/IU864RawRelativeOn871.log 2>&1 || { tail -40 logs/IU864RawRelativeOn871.log; exit 1; }
build/ConeGame8111.olean: build/IUPrintedFiniteSupport871.olean build/LNGraphs.olean build/LeanPool/AFormalizationOfBorelDeterminacyInLean/Proof/BorelDeterminacy.olean
	@mkdir -p $(@D); echo ConeGame8111; lean -j2 -DwarningAsError=true -R stock -o $@ stock/ConeGame8111.lean > logs/ConeGame8111.log 2>&1 || { tail -40 logs/ConeGame8111.log; exit 1; }
build/IUYuRawConeGameAdapter8114.olean: build/IUYuRawConeABI8114.olean build/ConeGame8111.olean
	@mkdir -p $(@D); echo IUYuRawConeGameAdapter8114; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuRawConeGameAdapter8114.lean > logs/IUYuRawConeGameAdapter8114.log 2>&1 || { tail -40 logs/IUYuRawConeGameAdapter8114.log; exit 1; }
build/IUYuYtoBOn871.olean: build/IU864RawRelativeOn871.olean build/PrintedRawUltrafilterFlip845.olean
	@mkdir -p $(@D); echo IUYuYtoBOn871; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuYtoBOn871.lean > logs/IUYuYtoBOn871.log 2>&1 || { tail -40 logs/IUYuYtoBOn871.log; exit 1; }
build/IUYuBankBorel.olean: build/IU864RawRelativeOn871.olean
	@mkdir -p $(@D); echo IUYuBankBorel; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuBankBorel.lean > logs/IUYuBankBorel.log 2>&1 || { tail -40 logs/IUYuBankBorel.log; exit 1; }
build/IUYuRelativeGameOn871.olean: build/IU864RawRelativeOn871.olean build/IUYuRawConeGameAdapter8114.olean
	@mkdir -p $(@D); echo IUYuRelativeGameOn871; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuRelativeGameOn871.lean > logs/IUYuRelativeGameOn871.log 2>&1 || { tail -40 logs/IUYuRelativeGameOn871.log; exit 1; }
build/IUYuFirstOracleOn871.olean: build/IU864RawRelativeOn871.olean build/IUYuBankBorel.olean
	@mkdir -p $(@D); echo IUYuFirstOracleOn871; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuFirstOracleOn871.lean > logs/IUYuFirstOracleOn871.log 2>&1 || { tail -40 logs/IUYuFirstOracleOn871.log; exit 1; }
build/IUYuOrbit.olean: build/IUYuRelativeGameOn871.olean
	@mkdir -p $(@D); echo IUYuOrbit; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuOrbit.lean > logs/IUYuOrbit.log 2>&1 || { tail -40 logs/IUYuOrbit.log; exit 1; }
build/IUYuStatements.olean: build/IUYuRelativeGameOn871.olean build/IUYuYtoBOn871.olean build/IUYuFirstOracleOn871.olean
	@mkdir -p $(@D); echo IUYuStatements; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuStatements.lean > logs/IUYuStatements.log 2>&1 || { tail -40 logs/IUYuStatements.log; exit 1; }
build/IUYuFixedMass.olean: build/IUYuRelativeGameOn871.olean
	@mkdir -p $(@D); echo IUYuFixedMass; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuFixedMass.lean > logs/IUYuFixedMass.log 2>&1 || { tail -40 logs/IUYuFixedMass.log; exit 1; }
build/IUYuSplitting.olean: build/IUYuRelativeGameOn871.olean
	@mkdir -p $(@D); echo IUYuSplitting; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuSplitting.lean > logs/IUYuSplitting.log 2>&1 || { tail -40 logs/IUYuSplitting.log; exit 1; }
build/IUYuHalting.olean: build/IUYuRelativeGameOn871.olean
	@mkdir -p $(@D); echo IUYuHalting; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuHalting.lean > logs/IUYuHalting.log 2>&1 || { tail -40 logs/IUYuHalting.log; exit 1; }
build/IUYuOrbitCover.olean: build/IUYuOrbit.olean
	@mkdir -p $(@D); echo IUYuOrbitCover; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuOrbitCover.lean > logs/IUYuOrbitCover.log 2>&1 || { tail -40 logs/IUYuOrbitCover.log; exit 1; }
build/IUYuJoin.olean: build/IUYuStatements.olean
	@mkdir -p $(@D); echo IUYuJoin; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuJoin.lean > logs/IUYuJoin.log 2>&1 || { tail -40 logs/IUYuJoin.log; exit 1; }
build/IUYuStrategyPlay.olean: build/IUYuSplitting.olean
	@mkdir -p $(@D); echo IUYuStrategyPlay; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuStrategyPlay.lean > logs/IUYuStrategyPlay.log 2>&1 || { tail -40 logs/IUYuStrategyPlay.log; exit 1; }
build/IUYuComparison.olean: build/IUYuSplitting.olean
	@mkdir -p $(@D); echo IUYuComparison; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuComparison.lean > logs/IUYuComparison.log 2>&1 || { tail -40 logs/IUYuComparison.log; exit 1; }
build/IUYuDispatch.olean: build/IUYuStatements.olean
	@mkdir -p $(@D); echo IUYuDispatch; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuDispatch.lean > logs/IUYuDispatch.log 2>&1 || { tail -40 logs/IUYuDispatch.log; exit 1; }
build/IUYuOrbitFinish.olean: build/IUYuOrbitCover.olean build/IUYuStatements.olean
	@mkdir -p $(@D); echo IUYuOrbitFinish; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuOrbitFinish.lean > logs/IUYuOrbitFinish.log 2>&1 || { tail -40 logs/IUYuOrbitFinish.log; exit 1; }
build/IUYuFixedGame.olean: build/IUYuJoin.olean build/IUYuFixedMass.olean build/IUYuStrategyPlay.olean build/IUYuComparison.olean
	@mkdir -p $(@D); echo IUYuFixedGame; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuFixedGame.lean > logs/IUYuFixedGame.log 2>&1 || { tail -40 logs/IUYuFixedGame.log; exit 1; }
build/IUYuFiberCodes.olean: build/IUYuOrbitFinish.olean
	@mkdir -p $(@D); echo IUYuFiberCodes; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuFiberCodes.lean > logs/IUYuFiberCodes.log 2>&1 || { tail -40 logs/IUYuFiberCodes.log; exit 1; }
build/IUYuJumpDock.olean: build/IUYuFixedGame.olean build/IUYuDispatch.olean build/IUYuHalting.olean
	@mkdir -p $(@D); echo IUYuJumpDock; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuJumpDock.lean > logs/IUYuJumpDock.log 2>&1 || { tail -40 logs/IUYuJumpDock.log; exit 1; }
build/IUYuUniformInner.olean: build/IUYuFiberCodes.olean
	@mkdir -p $(@D); echo IUYuUniformInner; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuUniformInner.lean > logs/IUYuUniformInner.log 2>&1 || { tail -40 logs/IUYuUniformInner.log; exit 1; }
build/IUYuFiniteArithmetic.olean: build/IUYuJumpDock.olean
	@mkdir -p $(@D); echo IUYuFiniteArithmetic; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuFiniteArithmetic.lean > logs/IUYuFiniteArithmetic.log 2>&1 || { tail -40 logs/IUYuFiniteArithmetic.log; exit 1; }
build/IUYuEvaluationRecords.olean: build/IUYuFiniteArithmetic.olean
	@mkdir -p $(@D); echo IUYuEvaluationRecords; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuEvaluationRecords.lean > logs/IUYuEvaluationRecords.log 2>&1 || { tail -40 logs/IUYuEvaluationRecords.log; exit 1; }
build/IUYuRecordCheck.olean: build/IUYuEvaluationRecords.olean
	@mkdir -p $(@D); echo IUYuRecordCheck; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuRecordCheck.lean > logs/IUYuRecordCheck.log 2>&1 || { tail -40 logs/IUYuRecordCheck.log; exit 1; }
build/IUYuClopenNumbers.olean: build/IUYuRecordCheck.olean
	@mkdir -p $(@D); echo IUYuClopenNumbers; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuClopenNumbers.lean > logs/IUYuClopenNumbers.log 2>&1 || { tail -40 logs/IUYuClopenNumbers.log; exit 1; }
build/IUYuStageTiles.olean: build/IUYuClopenNumbers.olean
	@mkdir -p $(@D); echo IUYuStageTiles; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuStageTiles.lean > logs/IUYuStageTiles.log 2>&1 || { tail -40 logs/IUYuStageTiles.log; exit 1; }
build/IUYuTailLaw.olean: build/IUYuStageTiles.olean build/IUYuOrbitFinish.olean
	@mkdir -p $(@D); echo IUYuTailLaw; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuTailLaw.lean > logs/IUYuTailLaw.log 2>&1 || { tail -40 logs/IUYuTailLaw.log; exit 1; }
build/IUYuStageNames.olean: build/IUYuStageTiles.olean
	@mkdir -p $(@D); echo IUYuStageNames; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuStageNames.lean > logs/IUYuStageNames.log 2>&1 || { tail -40 logs/IUYuStageNames.log; exit 1; }
build/IUYuFailureRuns.olean: build/IUYuTailLaw.olean
	@mkdir -p $(@D); echo IUYuFailureRuns; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuFailureRuns.lean > logs/IUYuFailureRuns.log 2>&1 || { tail -40 logs/IUYuFailureRuns.log; exit 1; }
build/IUYuMassQueries.olean: build/IUYuStageNames.olean
	@mkdir -p $(@D); echo IUYuMassQueries; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuMassQueries.lean > logs/IUYuMassQueries.log 2>&1 || { tail -40 logs/IUYuMassQueries.log; exit 1; }
build/IUYuCappedRecords.olean: build/IUYuMassQueries.olean
	@mkdir -p $(@D); echo IUYuCappedRecords; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuCappedRecords.lean > logs/IUYuCappedRecords.log 2>&1 || { tail -40 logs/IUYuCappedRecords.log; exit 1; }
build/IUYuRunEnumerator.olean: build/IUYuFailureRuns.olean build/IUYuCappedRecords.olean
	@mkdir -p $(@D); echo IUYuRunEnumerator; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuRunEnumerator.lean > logs/IUYuRunEnumerator.log 2>&1 || { tail -40 logs/IUYuRunEnumerator.log; exit 1; }
build/IUYuBorelEquivalence.olean: build/IUYuUniformInner.olean build/IUYuRunEnumerator.olean
	@mkdir -p $(@D); echo IUYuBorelEquivalence; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IUYuBorelEquivalence.lean > logs/IUYuBorelEquivalence.log 2>&1 || { tail -40 logs/IUYuBorelEquivalence.log; exit 1; }
build/CohenModel.olean: 
	@mkdir -p $(@D); echo CohenModel; lean -j2 -DwarningAsError=true -R stock -o $@ stock/CohenModel.lean > logs/CohenModel.log 2>&1 || { tail -40 logs/CohenModel.log; exit 1; }
build/IU823Sem.olean: build/CohenModel.olean
	@mkdir -p $(@D); echo IU823Sem; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Sem.lean > logs/IU823Sem.log 2>&1 || { tail -40 logs/IU823Sem.log; exit 1; }
build/IU823Def.olean: build/IU823Sem.olean
	@mkdir -p $(@D); echo IU823Def; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Def.lean > logs/IU823Def.log 2>&1 || { tail -40 logs/IU823Def.log; exit 1; }
build/IU823LogicFO.olean: build/IU823Def.olean
	@mkdir -p $(@D); echo IU823LogicFO; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823LogicFO.lean > logs/IU823LogicFO.log 2>&1 || { tail -40 logs/IU823LogicFO.log; exit 1; }
build/IU823Tac.olean: build/IU823LogicFO.olean
	@mkdir -p $(@D); echo IU823Tac; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Tac.lean > logs/IU823Tac.log 2>&1 || { tail -40 logs/IU823Tac.log; exit 1; }
build/IU823Ord.olean: build/IU823Tac.olean
	@mkdir -p $(@D); echo IU823Ord; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Ord.lean > logs/IU823Ord.log 2>&1 || { tail -40 logs/IU823Ord.log; exit 1; }
build/IU823IterFO.olean: build/IU823Ord.olean
	@mkdir -p $(@D); echo IU823IterFO; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823IterFO.lean > logs/IU823IterFO.log 2>&1 || { tail -40 logs/IU823IterFO.log; exit 1; }
build/IU823Pair.olean: build/IU823IterFO.olean
	@mkdir -p $(@D); echo IU823Pair; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Pair.lean > logs/IU823Pair.log 2>&1 || { tail -40 logs/IU823Pair.log; exit 1; }
build/IU823Functions.olean: build/IU823Pair.olean
	@mkdir -p $(@D); echo IU823Functions; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Functions.lean > logs/IU823Functions.log 2>&1 || { tail -40 logs/IU823Functions.log; exit 1; }
build/IU823Machine.olean: build/IU823Functions.olean
	@mkdir -p $(@D); echo IU823Machine; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Machine.lean > logs/IU823Machine.log 2>&1 || { tail -40 logs/IU823Machine.log; exit 1; }
build/IU823Finite.olean: build/IU823Machine.olean
	@mkdir -p $(@D); echo IU823Finite; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Finite.lean > logs/IU823Finite.log 2>&1 || { tail -40 logs/IU823Finite.log; exit 1; }
build/IU823PC.olean: build/IU823Finite.olean
	@mkdir -p $(@D); echo IU823PC; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823PC.lean > logs/IU823PC.log 2>&1 || { tail -40 logs/IU823PC.log; exit 1; }
build/IU823Ops.olean: build/IU823PC.olean
	@mkdir -p $(@D); echo IU823Ops; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Ops.lean > logs/IU823Ops.log 2>&1 || { tail -40 logs/IU823Ops.log; exit 1; }
build/IU823Real.olean: build/IU823Ops.olean
	@mkdir -p $(@D); echo IU823Real; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Real.lean > logs/IU823Real.log 2>&1 || { tail -40 logs/IU823Real.log; exit 1; }
build/IU823Join.olean: build/IU823Real.olean
	@mkdir -p $(@D); echo IU823Join; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Join.lean > logs/IU823Join.log 2>&1 || { tail -40 logs/IU823Join.log; exit 1; }
build/IU823WordsFO.olean: build/IU823Join.olean
	@mkdir -p $(@D); echo IU823WordsFO; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823WordsFO.lean > logs/IU823WordsFO.log 2>&1 || { tail -40 logs/IU823WordsFO.log; exit 1; }
build/IU823Game.olean: build/IU823WordsFO.olean
	@mkdir -p $(@D); echo IU823Game; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Game.lean > logs/IU823Game.log 2>&1 || { tail -40 logs/IU823Game.log; exit 1; }
build/IU823Runs.olean: build/IU823Game.olean
	@mkdir -p $(@D); echo IU823Runs; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Runs.lean > logs/IU823Runs.log 2>&1 || { tail -40 logs/IU823Runs.log; exit 1; }
build/IU823FusionFO.olean: build/IU823Runs.olean
	@mkdir -p $(@D); echo IU823FusionFO; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823FusionFO.lean > logs/IU823FusionFO.log 2>&1 || { tail -40 logs/IU823FusionFO.log; exit 1; }
build/IU823NoI.olean: build/IU823FusionFO.olean
	@mkdir -p $(@D); echo IU823NoI; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823NoI.lean > logs/IU823NoI.log 2>&1 || { tail -40 logs/IU823NoI.log; exit 1; }
build/J821Statement.olean: build/IU823NoI.olean
	@mkdir -p $(@D); echo J821Statement; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Statement.lean > logs/J821Statement.log 2>&1 || { tail -40 logs/J821Statement.log; exit 1; }
build/J821Language.olean: build/J821Statement.olean
	@mkdir -p $(@D); echo J821Language; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Language.lean > logs/J821Language.log 2>&1 || { tail -40 logs/J821Language.log; exit 1; }
build/J821Readout.olean: build/J821Language.olean
	@mkdir -p $(@D); echo J821Readout; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Readout.lean > logs/J821Readout.log 2>&1 || { tail -40 logs/J821Readout.log; exit 1; }
build/J821Games.olean: build/J821Readout.olean
	@mkdir -p $(@D); echo J821Games; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Games.lean > logs/J821Games.log 2>&1 || { tail -40 logs/J821Games.log; exit 1; }
build/IU823Opcode.olean: build/IU823Real.olean
	@mkdir -p $(@D); echo IU823Opcode; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Opcode.lean > logs/IU823Opcode.log 2>&1 || { tail -40 logs/IU823Opcode.log; exit 1; }
build/IU823Codes.olean: build/IU823Opcode.olean
	@mkdir -p $(@D); echo IU823Codes; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Codes.lean > logs/IU823Codes.log 2>&1 || { tail -40 logs/IU823Codes.log; exit 1; }
build/J821Cylinders.olean: build/J821Games.olean build/IU823Codes.olean
	@mkdir -p $(@D); echo J821Cylinders; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Cylinders.lean > logs/J821Cylinders.log 2>&1 || { tail -40 logs/J821Cylinders.log; exit 1; }
build/J821FirstFit.olean: build/J821Cylinders.olean
	@mkdir -p $(@D); echo J821FirstFit; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821FirstFit.lean > logs/J821FirstFit.log 2>&1 || { tail -40 logs/J821FirstFit.log; exit 1; }
build/J821Greedy.olean: build/J821FirstFit.olean
	@mkdir -p $(@D); echo J821Greedy; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Greedy.lean > logs/J821Greedy.log 2>&1 || { tail -40 logs/J821Greedy.log; exit 1; }
build/J821Category.olean: build/J821Greedy.olean
	@mkdir -p $(@D); echo J821Category; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Category.lean > logs/J821Category.log 2>&1 || { tail -40 logs/J821Category.log; exit 1; }
build/J821Runs.olean: build/J821Category.olean
	@mkdir -p $(@D); echo J821Runs; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Runs.lean > logs/J821Runs.log 2>&1 || { tail -40 logs/J821Runs.log; exit 1; }
build/J821Choice.olean: build/J821Runs.olean
	@mkdir -p $(@D); echo J821Choice; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Choice.lean > logs/J821Choice.log 2>&1 || { tail -40 logs/J821Choice.log; exit 1; }
build/J821Solovay.olean: build/J821Choice.olean
	@mkdir -p $(@D); echo J821Solovay; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Solovay.lean > logs/J821Solovay.log 2>&1 || { tail -40 logs/J821Solovay.log; exit 1; }
build/J821Avoid.olean: build/J821Solovay.olean
	@mkdir -p $(@D); echo J821Avoid; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Avoid.lean > logs/J821Avoid.log 2>&1 || { tail -40 logs/J821Avoid.log; exit 1; }
build/J821Pigeon.olean: build/J821Avoid.olean
	@mkdir -p $(@D); echo J821Pigeon; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Pigeon.lean > logs/J821Pigeon.log 2>&1 || { tail -40 logs/J821Pigeon.log; exit 1; }
build/J821Counts.olean: build/J821Pigeon.olean
	@mkdir -p $(@D); echo J821Counts; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Counts.lean > logs/J821Counts.log 2>&1 || { tail -40 logs/J821Counts.log; exit 1; }
build/J821Sum.olean: build/J821Counts.olean
	@mkdir -p $(@D); echo J821Sum; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Sum.lean > logs/J821Sum.log 2>&1 || { tail -40 logs/J821Sum.log; exit 1; }
build/J821Levels.olean: build/J821Sum.olean
	@mkdir -p $(@D); echo J821Levels; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Levels.lean > logs/J821Levels.log 2>&1 || { tail -40 logs/J821Levels.log; exit 1; }
build/J821Budget.olean: build/J821Levels.olean
	@mkdir -p $(@D); echo J821Budget; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Budget.lean > logs/J821Budget.log 2>&1 || { tail -40 logs/J821Budget.log; exit 1; }
build/J821Union.olean: build/J821Budget.olean
	@mkdir -p $(@D); echo J821Union; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Union.lean > logs/J821Union.log 2>&1 || { tail -40 logs/J821Union.log; exit 1; }
build/J821Bank.olean: build/J821Union.olean
	@mkdir -p $(@D); echo J821Bank; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Bank.lean > logs/J821Bank.log 2>&1 || { tail -40 logs/J821Bank.log; exit 1; }
build/J821Danger.olean: build/J821Bank.olean
	@mkdir -p $(@D); echo J821Danger; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Danger.lean > logs/J821Danger.log 2>&1 || { tail -40 logs/J821Danger.log; exit 1; }
build/J821Slices.olean: build/J821Danger.olean
	@mkdir -p $(@D); echo J821Slices; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Slices.lean > logs/J821Slices.log 2>&1 || { tail -40 logs/J821Slices.log; exit 1; }
build/J821Approx.olean: build/J821Slices.olean
	@mkdir -p $(@D); echo J821Approx; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Approx.lean > logs/J821Approx.log 2>&1 || { tail -40 logs/J821Approx.log; exit 1; }
build/J821Masks.olean: build/J821Approx.olean
	@mkdir -p $(@D); echo J821Masks; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Masks.lean > logs/J821Masks.log 2>&1 || { tail -40 logs/J821Masks.log; exit 1; }
build/J821Batches.olean: build/J821Masks.olean
	@mkdir -p $(@D); echo J821Batches; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Batches.lean > logs/J821Batches.log 2>&1 || { tail -40 logs/J821Batches.log; exit 1; }
build/J821Open.olean: build/J821Batches.olean
	@mkdir -p $(@D); echo J821Open; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Open.lean > logs/J821Open.log 2>&1 || { tail -40 logs/J821Open.log; exit 1; }
build/J821Optimal.olean: build/J821Open.olean
	@mkdir -p $(@D); echo J821Optimal; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Optimal.lean > logs/J821Optimal.log 2>&1 || { tail -40 logs/J821Optimal.log; exit 1; }
build/IU823Interpret.olean: build/IU823Runs.olean build/IU823Codes.olean
	@mkdir -p $(@D); echo IU823Interpret; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU823Interpret.lean > logs/IU823Interpret.log 2>&1 || { tail -40 logs/IU823Interpret.log; exit 1; }
build/IU8111Content.olean: build/J821Optimal.olean build/IU823Interpret.olean
	@mkdir -p $(@D); echo IU8111Content; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Content.lean > logs/IU8111Content.log 2>&1 || { tail -40 logs/IU8111Content.log; exit 1; }
build/IU8111Upper.olean: build/IU8111Content.olean
	@mkdir -p $(@D); echo IU8111Upper; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Upper.lean > logs/IU8111Upper.log 2>&1 || { tail -40 logs/IU8111Upper.log; exit 1; }
build/IU8111Board.olean: build/IU8111Upper.olean
	@mkdir -p $(@D); echo IU8111Board; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Board.lean > logs/IU8111Board.log 2>&1 || { tail -40 logs/IU8111Board.log; exit 1; }
build/IU8111Cost.olean: build/IU8111Board.olean
	@mkdir -p $(@D); echo IU8111Cost; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Cost.lean > logs/IU8111Cost.log 2>&1 || { tail -40 logs/IU8111Cost.log; exit 1; }
build/IU8111Exhaustion.olean: build/IU8111Board.olean
	@mkdir -p $(@D); echo IU8111Exhaustion; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Exhaustion.lean > logs/IU8111Exhaustion.log 2>&1 || { tail -40 logs/IU8111Exhaustion.log; exit 1; }
build/IU8111Play.olean: build/IU8111Exhaustion.olean
	@mkdir -p $(@D); echo IU8111Play; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Play.lean > logs/IU8111Play.log 2>&1 || { tail -40 logs/IU8111Play.log; exit 1; }
build/IU8111Equality.olean: build/IU8111Cost.olean build/IU8111Play.olean
	@mkdir -p $(@D); echo IU8111Equality; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Equality.lean > logs/IU8111Equality.log 2>&1 || { tail -40 logs/IU8111Equality.log; exit 1; }
build/IU8111DC.olean: build/IU8111Equality.olean
	@mkdir -p $(@D); echo IU8111DC; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111DC.lean > logs/IU8111DC.log 2>&1 || { tail -40 logs/IU8111DC.log; exit 1; }
build/IU8111Compact.olean: build/IU8111Content.olean
	@mkdir -p $(@D); echo IU8111Compact; lean -j2 -DwarningAsError=true -R stock -o $@ stock/IU8111Compact.lean > logs/IU8111Compact.log 2>&1 || { tail -40 logs/IU8111Compact.log; exit 1; }
build/YuDCChoices.olean: build/IU8111DC.olean
	@mkdir -p $(@D); echo YuDCChoices; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuDCChoices.lean > logs/YuDCChoices.log 2>&1 || { tail -40 logs/YuDCChoices.log; exit 1; }
build/YuWeights.olean: build/YuDCChoices.olean build/IU8111Compact.olean
	@mkdir -p $(@D); echo YuWeights; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuWeights.lean > logs/YuWeights.log 2>&1 || { tail -40 logs/YuWeights.log; exit 1; }
build/YuCount.olean: build/YuWeights.olean
	@mkdir -p $(@D); echo YuCount; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuCount.lean > logs/YuCount.log 2>&1 || { tail -40 logs/YuCount.log; exit 1; }
build/YuRules.olean: build/YuCount.olean
	@mkdir -p $(@D); echo YuRules; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuRules.lean > logs/YuRules.log 2>&1 || { tail -40 logs/YuRules.log; exit 1; }
build/YuVerify.olean: build/YuRules.olean
	@mkdir -p $(@D); echo YuVerify; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuVerify.lean > logs/YuVerify.log 2>&1 || { tail -40 logs/YuVerify.log; exit 1; }
build/YuCertificates.olean: build/YuVerify.olean
	@mkdir -p $(@D); echo YuCertificates; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuCertificates.lean > logs/YuCertificates.log 2>&1 || { tail -40 logs/YuCertificates.log; exit 1; }
build/YuCompiler.olean: build/YuCertificates.olean
	@mkdir -p $(@D); echo YuCompiler; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuCompiler.lean > logs/YuCompiler.log 2>&1 || { tail -40 logs/YuCompiler.log; exit 1; }
build/YuOracle.olean: build/YuCompiler.olean
	@mkdir -p $(@D); echo YuOracle; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuOracle.lean > logs/YuOracle.log 2>&1 || { tail -40 logs/YuOracle.log; exit 1; }
build/YuCapped.olean: build/YuOracle.olean
	@mkdir -p $(@D); echo YuCapped; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuCapped.lean > logs/YuCapped.log 2>&1 || { tail -40 logs/YuCapped.log; exit 1; }
build/YuFirstLayer.olean: build/YuCapped.olean
	@mkdir -p $(@D); echo YuFirstLayer; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuFirstLayer.lean > logs/YuFirstLayer.log 2>&1 || { tail -40 logs/YuFirstLayer.log; exit 1; }
build/YuCuts.olean: build/YuFirstLayer.olean
	@mkdir -p $(@D); echo YuCuts; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuCuts.lean > logs/YuCuts.log 2>&1 || { tail -40 logs/YuCuts.log; exit 1; }
build/YuCylinder.olean: build/YuCuts.olean
	@mkdir -p $(@D); echo YuCylinder; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuCylinder.lean > logs/YuCylinder.log 2>&1 || { tail -40 logs/YuCylinder.log; exit 1; }
build/YuTreeGain.olean: build/YuCylinder.olean
	@mkdir -p $(@D); echo YuTreeGain; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuTreeGain.lean > logs/YuTreeGain.log 2>&1 || { tail -40 logs/YuTreeGain.log; exit 1; }
build/YuRates.olean: build/YuTreeGain.olean
	@mkdir -p $(@D); echo YuRates; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuRates.lean > logs/YuRates.log 2>&1 || { tail -40 logs/YuRates.log; exit 1; }
build/YuRecurrence.olean: build/YuRates.olean
	@mkdir -p $(@D); echo YuRecurrence; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuRecurrence.lean > logs/YuRecurrence.log 2>&1 || { tail -40 logs/YuRecurrence.log; exit 1; }
build/YuNative.olean: build/YuRecurrence.olean
	@mkdir -p $(@D); echo YuNative; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuNative.lean > logs/YuNative.log 2>&1 || { tail -40 logs/YuNative.log; exit 1; }
build/YuJump.olean: build/YuNative.olean
	@mkdir -p $(@D); echo YuJump; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuJump.lean > logs/YuJump.log 2>&1 || { tail -40 logs/YuJump.log; exit 1; }
build/YuFixedNull.olean: build/YuJump.olean
	@mkdir -p $(@D); echo YuFixedNull; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuFixedNull.lean > logs/YuFixedNull.log 2>&1 || { tail -40 logs/YuFixedNull.log; exit 1; }
build/YuConull.olean: build/YuFixedNull.olean
	@mkdir -p $(@D); echo YuConull; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuConull.lean > logs/YuConull.log 2>&1 || { tail -40 logs/YuConull.log; exit 1; }
build/YuTail.olean: build/YuConull.olean
	@mkdir -p $(@D); echo YuTail; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuTail.lean > logs/YuTail.log 2>&1 || { tail -40 logs/YuTail.log; exit 1; }
build/YuRelation.olean: build/YuTail.olean
	@mkdir -p $(@D); echo YuRelation; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuRelation.lean > logs/YuRelation.log 2>&1 || { tail -40 logs/YuRelation.log; exit 1; }
build/YuProgram.olean: build/YuRelation.olean
	@mkdir -p $(@D); echo YuProgram; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuProgram.lean > logs/YuProgram.log 2>&1 || { tail -40 logs/YuProgram.log; exit 1; }
build/YuFamily.olean: build/YuProgram.olean
	@mkdir -p $(@D); echo YuFamily; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuFamily.lean > logs/YuFamily.log 2>&1 || { tail -40 logs/YuFamily.log; exit 1; }
build/YuFixedBoard.olean: build/YuFamily.olean
	@mkdir -p $(@D); echo YuFixedBoard; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuFixedBoard.lean > logs/YuFixedBoard.log 2>&1 || { tail -40 logs/YuFixedBoard.log; exit 1; }
build/YuSaturation.olean: build/YuFixedBoard.olean
	@mkdir -p $(@D); echo YuSaturation; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuSaturation.lean > logs/YuSaturation.log 2>&1 || { tail -40 logs/YuSaturation.log; exit 1; }
build/YuNativeScope.olean: build/YuSaturation.olean
	@mkdir -p $(@D); echo YuNativeScope; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuNativeScope.lean > logs/YuNativeScope.log 2>&1 || { tail -40 logs/YuNativeScope.log; exit 1; }
build/YuUniversal.olean: build/YuNativeScope.olean
	@mkdir -p $(@D); echo YuUniversal; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuUniversal.lean > logs/YuUniversal.log 2>&1 || { tail -40 logs/YuUniversal.log; exit 1; }
build/YuDCNative.olean: build/YuUniversal.olean
	@mkdir -p $(@D); echo YuDCNative; lean -j2 -DwarningAsError=true -R stock -o $@ stock/YuDCNative.lean > logs/YuDCNative.log 2>&1 || { tail -40 logs/YuDCNative.log; exit 1; }
build/AuditNative.olean: build/YuDCNative.olean
	@mkdir -p $(@D); echo AuditNative; lean -j2 -DwarningAsError=true -R stock -o $@ stock/AuditNative.lean > logs/AuditNative.log 2>&1 || { tail -40 logs/AuditNative.log; exit 1; }
build/J821Thin.olean: build/J821Optimal.olean
	@mkdir -p $(@D); echo J821Thin; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Thin.lean > logs/J821Thin.log 2>&1 || { tail -40 logs/J821Thin.log; exit 1; }
build/J821Hulls.olean: build/J821Thin.olean
	@mkdir -p $(@D); echo J821Hulls; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Hulls.lean > logs/J821Hulls.log 2>&1 || { tail -40 logs/J821Hulls.log; exit 1; }
build/J821Core.olean: build/J821Hulls.olean
	@mkdir -p $(@D); echo J821Core; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Core.lean > logs/J821Core.log 2>&1 || { tail -40 logs/J821Core.log; exit 1; }
build/J821Walk.olean: build/J821Core.olean
	@mkdir -p $(@D); echo J821Walk; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Walk.lean > logs/J821Walk.log 2>&1 || { tail -40 logs/J821Walk.log; exit 1; }
build/J821Piece.olean: build/J821Walk.olean
	@mkdir -p $(@D); echo J821Piece; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Piece.lean > logs/J821Piece.log 2>&1 || { tail -40 logs/J821Piece.log; exit 1; }
build/J821Residual.olean: build/J821Piece.olean
	@mkdir -p $(@D); echo J821Residual; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Residual.lean > logs/J821Residual.log 2>&1 || { tail -40 logs/J821Residual.log; exit 1; }
build/J821Paste.olean: build/J821Residual.olean
	@mkdir -p $(@D); echo J821Paste; lean -j2 -DwarningAsError=true -R stock -o $@ stock/J821Paste.lean > logs/J821Paste.log 2>&1 || { tail -40 logs/J821Paste.log; exit 1; }
build/FixedPointTheorems/apply_cubical_sperner.olean: build/FixedPointTheorems/cubical_sperner.olean
	@mkdir -p $(@D); echo FixedPointTheorems.apply_cubical_sperner; lean -j2 -DwarningAsError=true -R stock -o $@ stock/FixedPointTheorems/apply_cubical_sperner.lean > logs/FixedPointTheorems.apply_cubical_sperner.log 2>&1 || { tail -40 logs/FixedPointTheorems.apply_cubical_sperner.log; exit 1; }
build/FixedPointTheorems/brouwer.olean: build/FixedPointTheorems/apply_cubical_sperner.olean build/FixedPointTheorems/convex_homeos.olean
	@mkdir -p $(@D); echo FixedPointTheorems.brouwer; lean -j2 -DwarningAsError=true -R stock -o $@ stock/FixedPointTheorems/brouwer.lean > logs/FixedPointTheorems.brouwer.log 2>&1 || { tail -40 logs/FixedPointTheorems.brouwer.log; exit 1; }
build/FixedPointTheorems/convex_homeos.olean: 
	@mkdir -p $(@D); echo FixedPointTheorems.convex_homeos; lean -j2 -DwarningAsError=true -R stock -o $@ stock/FixedPointTheorems/convex_homeos.lean > logs/FixedPointTheorems.convex_homeos.log 2>&1 || { tail -40 logs/FixedPointTheorems.convex_homeos.log; exit 1; }
build/FixedPointTheorems/cubical_sperner.olean: build/FixedPointTheorems/cubical_sperner_prep.olean
	@mkdir -p $(@D); echo FixedPointTheorems.cubical_sperner; lean -j2 -DwarningAsError=true -R stock -o $@ stock/FixedPointTheorems/cubical_sperner.lean > logs/FixedPointTheorems.cubical_sperner.log 2>&1 || { tail -40 logs/FixedPointTheorems.cubical_sperner.log; exit 1; }
build/FixedPointTheorems/cubical_sperner_prep.olean: 
	@mkdir -p $(@D); echo FixedPointTheorems.cubical_sperner_prep; lean -j2 -DwarningAsError=true -R stock -o $@ stock/FixedPointTheorems/cubical_sperner_prep.lean > logs/FixedPointTheorems.cubical_sperner_prep.log 2>&1 || { tail -40 logs/FixedPointTheorems.cubical_sperner_prep.log; exit 1; }
