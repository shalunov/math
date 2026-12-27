import I8111Family

/-! The full column play has exactly the prescribed component paths. Its adherence follows by injectivity at a common fixed level. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}

variable {ac : Brief824.Relative.choice M.toSets} {sys : System T k E A}


def Paths (A b : M.obj) := Thread (fun i => Path (stage A i)) (fun i => project M (arrow A i)) b

theorem Paths.node (v : Paths (M:=M) A b) (sys : System T k E A) (n : N M) :
    Nodes A n (shorten M b n) := by
  have e := shorten_spec M b n
  refine ⟨e.1,fun i => ?_⟩
  have p := (v.2 i).1
  have t := (v.2 (S i)).1
  rw [Along,e.2,e.2]
  exact ⟨⟨p.2 _,p.depth_eq _⟩,((sys.projection i).at_cut t n).symm.trans
    (congrArg (fun z => cut z n) (v.2 i).2)⟩

theorem Paths.map (v : Paths (M:=M) A b) (sys : System T k E A) :
    Maps M M.omega (letters A) (write M b M.omega) := by
  apply (draw_spec _ (shrinkD (V.const b) (Num.norm (V.root M)).s)).maps
  exact fun _ _ => (v.node sys _).bound

theorem Paths.cut (v : Paths (M:=M) A b) (sys : System T k E A) (n : N M) :
    TreeGame.cut (write M b M.omega) n = write M (shorten M b n) n.v := by
  apply ((v.map sys).clip (down _)).extN ((v.node sys n).write sys)
  intro i h
  rw [clip_get _ h,write_get _ i.ok,write_get _ h]
  apply seq_ext (shorten_spec _ _ _).1 (shorten_spec _ _ _).1
  intro j
  rw [(shorten_spec _ _ _).2,(shorten_spec _ _ _).2,(shorten_spec _ _ _).2]
  exact ((v.2 j).1.1.cut_cut (down n) (Sle.mpr h)).symm

theorem Paths.path (v : Paths (M:=M) A b) (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets) :
    Path (limit sys ac) (write M b M.omega) :=
  ⟨v.map sys,fun n => (positions_iff sys _).mpr ⟨_,_,v.node sys n,(v.cut sys n).symm⟩⟩

theorem Paths.projects (v : Paths (M:=M) A b) (sys : System T k E A)
    (ac : Brief824.Relative.choice M.toSets) (i : N M) :
    project M (coord A i) (write M b M.omega) = atRow b i := by
  have t := coordinate sys ac i
  apply path_ext (t.path (v.path sys ac)) (v.2 i).1
  intro n
  rw [t.at_cut (v.path sys ac),v.cut sys,(v.node sys n).read sys,(shorten_spec _ _ _).2]

theorem reflects (v : Strategy (limit sys ac) r s) (a : Path (limit sys ac) p)
    (b : ∀ i : N M, Follows M r (forwarded (limit sys ac) A r k s i) (project M (coord A i) p)) :
    Follows M r s p := by
  intro n _ t
  let i := S n
  have j := coordinate sys ac i
  have u := a.own t n.ok
  have l := a.own t (next n)
  have e := (transports (Legal.trimmed v (down i))).2 i
  have g := e.1.2 (leQ k i) _ l
  have h : trim (stage A i) r (forwarded (limit sys ac) A r k s i) i =
      atRow (bundle (limit sys ac) A r k i (trim (limit sys ac) r s i)) i :=
    ((system_levels sys ac r i).readback v i).trans (system_send (Legal.trimmed v (down i)) A k i)
  rw [← h,trim_get _ l,trim_get _ (projected_turn j l),a.depth_eq] at g
  have q := v.2 _ u
  rw [a.depth_eq] at q
  have eq : read M (coord A i) (snoc (cut p n) n (read M s (cut p n))) =
      read M (coord A i) (cut p i) := by
    rw [g,← j.at_cut a,← j.at_cut a,← b i n n.ok t]
    exact ((j.path a).edge n).symm
  obtain ⟨_,_,_,m⟩ := coord_inverse sys ac i _ (j.maps.2 _ (a.2 i))
    (by rw [j.length _ (a.2 i),a.depth_eq]; exact leQ _ _)
  have z := (m _ (a.2 i) rfl).trans (m _ q eq).symm
  have w := congrArg (fun f => read M f n.v) z
  change read M (cut p (S n)) n.v = _ at w
  rwa [cut_get _ (next n),snoc_last] at w

end IU8111DC.TreeGame.Challenge.Tower
