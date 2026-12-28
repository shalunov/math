import SharpAtomicRootPrograms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Par P : V.obj}

theorem sharp_root_atomic_truth (G : SharpTruthFrame V U Par)
    (syn : sharpLiteralSyntax V P G.C G.EL G.ER G.ML G.MR G.Mk G.Fl G.Fr G.Bdy)
    {e k i a : V.obj}
    (none : ∀ t, t = sharpTag V 5 ∨ t = sharpTag V 6 ∨ t = sharpTag V 7 →
      ∀ v, ¬ sharpTagAt V e t i v)
    (hc : V.mem (V.ordered (V.ordered e k) i) G.C) (ha : V.mem a G.E) :
    V.mem (V.ordered (V.ordered (V.ordered e k) i) a) G.S ↔
      sharpAtomic V G.EL G.ER G.ML G.MR G.Mk Par (V.ordered (V.ordered e k) i) a := by
  let c := V.ordered (V.ordered e k) i
  let d := V.ordered c a
  have hd := (G.nodes _).mpr ⟨c,a,hc,ha,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,fl,fr,bdy⟩ := syn
  have nc (t : Nat) (F : V.obj) (f : V.Rel G.C G.C F (sharpChildRead V (sharpTag V t)))
      (h : t = 5 ∨ t = 6 ∨ t = 7) (v : V.obj) (ev : V.atPair F c v) : False := by
    obtain ⟨u,_,p⟩ := (sharp_literal_child_read V _ _ _ _ _).mp
      ((f.2 _ _ hc (sharp_rel_bound_cross f ev).2).mp ev)
    exact h.elim (fun z => none _ (.inl (congrArg (sharpTag V) z)) _ p)
      (fun q => q.elim (fun z => none _ (.inr (.inl (congrArg (sharpTag V) z))) _ p)
        (fun z => none _ (.inr (.inr (congrArg (sharpTag V) z))) _ p))
  have notL (v : V.obj) (l : V.atPair G.L d v) : False := by
    obtain ⟨c',u,g,eq,_,p⟩ := (G.left.2 _ _ hd (sharp_rel_bound_cross G.left l).2).mp l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact nc 5 _ fl (.inl rfl) _ p
  have notQ : ¬V.mem d G.Q := by
    intro h
    obtain ⟨_,c',g,u,eq,p⟩ := (G.quant _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact nc 7 _ bdy (.inr (.inr rfl)) _ p
  change V.mem d G.S ↔ _
  rw [G.truth]
  constructor
  · rintro ⟨_,h⟩
    rcases h with h|⟨v,_,l,_,_⟩|⟨q,_⟩
    · obtain ⟨_,c',g,eq,atom⟩ := (G.atomic _).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact atom
    · exact (notL _ l).elim
    · exact (notQ q).elim
  · intro h
    exact ⟨hd,.inl ((G.atomic _).mpr ⟨hd,c,a,rfl,h⟩)⟩

theorem sharp_constant_assignment (V : ZFCModel.{0}) {U a : V.obj} (ha : V.mem a U) :
    ∃ f, V.Map f V.omega U ∧ ∀ i, V.mem i V.omega → V.atPair f i a := by
  obtain ⟨f,r⟩ := V.relate V.omega U (V.env a) (fun s => s 1 = s 2) (by int16410)
  change V.Rel V.omega U f (fun _ y => y = a) at r
  obtain ⟨m,_⟩ := r.map (fun i hi => ⟨a,ha,rfl,fun y _ e => e⟩)
  exact ⟨f,m,fun i hi => (r.2 _ _ hi ha).mpr rfl⟩

/-- Genuine literal marked Def recovers every old element of a
transitive interpreted stage, via the actual formula x∈a. -/
theorem sharp_marked_def_contains_transitive {W : V.obj}
    (step : sharpLiteralMarkedDef V Par U W) (transU : V.isTrans U) :
    V.sub U W := by
  obtain ⟨p,G,Entry,W₀,syn,real,env,input,endRows⟩ := sharp_native_parser_frame V U Par
  obtain ⟨w,_,uniq⟩ := sharp_literal_marked_def_exists_unique V Par U
  have eq := (uniq W step).trans (uniq W₀ real).symm
  subst W
  intro a ha
  obtain ⟨e,k,em,km,gram,ranks,parse⟩ :=
    sharp_atomic_root_program syn.1 2 3 0 1 (by decide) (by decide) (by decide) (sharp_mem_mask V)
  let c := V.ordered (V.ordered e k) V.empty
  have hc : V.mem c G.C := (syn.2.1 _).mpr
    ⟨e,k,V.empty,em,km,V.laws.infinity.1.1,rfl,ranks,gram⟩
  obtain ⟨g,gm,gread⟩ := sharp_constant_assignment V ha
  have ge := (env g).mpr gm
  refine (endRows a).mpr ⟨_,(G.nodes _).mpr ⟨c,g,hc,ge,rfl⟩,?_⟩
  have clean (t : V.obj) (ht : t = sharpTag V 5 ∨ t = sharpTag V 6 ∨ t = sharpTag V 7)
      (v : V.obj) (h : sharpTagAt V e t V.empty v) : False := by
    obtain ⟨htω,hiω,hvω⟩ := sharp_tag_index_range syn.1 em h
    have read := ((parse _ _ _ htω hiω hvω).mp h).2
    have child := ht.elim (fun e => e.symm ▸ (sharp_child_tags V).1)
      (fun r => r.elim (fun e => e.symm ▸ (sharp_child_tags V).2.1)
        (fun e => e.symm ▸ (sharp_child_tags V).2.2))
    rcases read with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact sharp_atomic_tag_not_child V (show 2 < 5 by decide) child
    · exact sharp_atomic_tag_not_child V (show 3 < 5 by decide) child
  have fields (t : Nat) (R : V.obj)
      (hR : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V t))) (i : V.obj) :
      V.atPair R c i ↔
        V.mem i V.omega ∧ ((t = 2 ∧ i = sharpTag V 0) ∨ (t = 3 ∧ i = sharpTag V 1)) := by
    have cv (a b : Nat) (e : sharpTag V a = sharpTag V b) : a = b :=
      Classical.byContradiction fun p => sharp_distinct_tags V p e
    have rd (hi : V.mem i V.omega) : V.atPair R c i ↔
        ((t = 2 ∧ i = sharpTag V 0) ∨ (t = 3 ∧ i = sharpTag V 1)) := by
      refine (hR.2 _ _ hc hi).trans ((sharp_literal_root_read V _ _ _ _ _).trans ?_)
      refine (parse _ _ _ (sharp_tag_natural V t) V.laws.infinity.1.1 hi).trans ?_
      exact ⟨fun ⟨_,h⟩ => h.elim (fun ⟨e,p⟩ => .inl ⟨cv _ _ e,p⟩)
        (fun ⟨e,p⟩ => .inr ⟨cv _ _ e,p⟩),
        fun h => ⟨rfl,h.elim (fun ⟨e,p⟩ => .inl ⟨congrArg (sharpTag V) e,p⟩)
          (fun ⟨e,p⟩ => .inr ⟨congrArg (sharpTag V) e,p⟩)⟩⟩
    exact ⟨fun h => ⟨(sharp_rel_bound_cross hR h).2,(rd (sharp_rel_bound_cross hR h).2).mp h⟩,
      fun ⟨hi,h⟩ => (rd hi).mpr h⟩
  have spec := syn
  obtain ⟨_,_,el,er,ml,mr,mk,_,_,_⟩ := spec
  intro x
  constructor
  · intro xa
    have xU := transU _ ha _ xa
    obtain ⟨t,ht,push⟩ := G.closure g x ge xU
    have mt := G.env _ ht
    have atom : sharpAtomic V G.EL G.ER G.ML G.MR G.Mk Par c t := by
      refine .inr (.inl ⟨sharpTag V 0,sharpTag V 1,x,a,?_,?_,push.1,?_,xa⟩)
      · exact (fields 2 _ ml _).mpr ⟨sharp_tag_natural V 0,.inl ⟨rfl,rfl⟩⟩
      · exact (fields 3 _ mr _).mpr ⟨sharp_tag_natural V 1,.inr ⟨rfl,rfl⟩⟩
      · exact push.2 V.empty (sharpTag V 1) a V.laws.infinity.1.1 rfl (gread _ V.laws.infinity.1.1)
    exact ⟨xU,(sharp_row_read_after_push G input hc ge ht xU push).mpr
      ((sharp_root_atomic_truth G syn clean hc ht).mpr atom)⟩
  · rintro ⟨xU,rd⟩
    obtain ⟨t,ht,push⟩ := G.closure g x ge xU
    have atom := (sharp_root_atomic_truth G syn clean hc ht).mp
      ((sharp_row_read_after_push G input hc ge ht xU push).mp rd)
    rcases atom with ⟨i,j,z,h,_,_,_⟩|⟨i,j,y,z,li,rj,ty,tz,mem⟩|⟨i,z,h,_,_⟩
    · rcases ((fields 0 _ el _).mp h).2 with ⟨e,_⟩|⟨e,_⟩ <;> contradiction
    · have ei : i = sharpTag V 0 := (((fields 2 _ ml _).mp li).2).elim And.right
        (fun e => (by decide : 2 ≠ 3) e.1 |>.elim)
      have ej : j = sharpTag V 1 := (((fields 3 _ mr _).mp rj).2).elim
        (fun e => (by decide : 3 ≠ 2) e.1 |>.elim) And.right
      subst i j
      have ty' := (map_at (G.env _ ht) ty).symm.trans (map_at (G.env _ ht) push.1)
      have at1 := push.2 V.empty (sharpTag V 1) a V.laws.infinity.1.1 rfl
        (gread _ V.laws.infinity.1.1)
      have tz' := (map_at (G.env _ ht) tz).symm.trans (map_at (G.env _ ht) at1)
      exact ty' ▸ tz' ▸ mem
    · rcases ((fields 4 _ mk _).mp h).2 with ⟨e,_⟩|⟨e,_⟩ <;> contradiction

end IU13B2.Dyadic.InternalTree.Loom
