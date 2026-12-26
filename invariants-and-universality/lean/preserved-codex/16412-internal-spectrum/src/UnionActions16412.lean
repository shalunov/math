import ActionGraphs16412

/-! A directed union of free actions is again free. The domain and the graph
are sets of the model, including at the final uncountable limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {U X R i r I A B : M.obj}

def Common (G P : GroupCode M) (U r : M.obj) :=
  ∀ p q, M.mem p r → M.mem q r →
    ∃ b, Admissible G P U b ∧ M.sub b r ∧ M.mem p b ∧ M.mem q b

theorem union_action (hc : Common G P U r) (ne : ∃ p, M.mem p r) :
    ∃ A, Action G P A r ∧ Values M r U ∧ M.AtMost A r := by
  obtain ⟨A,hA⟩ := M.cut G.carrier (M.env r)
    (fun t => ∃ y, M.atPair (t 1) (t 0) y) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x G.carrier ∧ ∃ y, M.atPair r x y at hA
  have dom {x y} (e : M.atPair r x y) : M.mem x A ∧ M.mem y P.carrier ∧ M.mem y U := by
    obtain ⟨b,⟨B,h,_,v⟩,_,m,_⟩ := hc _ _ e e
    have d := pair_domain h.graph (show M.atPair b x y from m)
    exact ⟨(hA _).mpr ⟨h.sub.1 _ d.1,y,e⟩,d.2,v _ _ m⟩
  have eq {x y} (e : M.atPair r x y) : M.app r x = y := by
    apply M.laws.application _ _ _ e
    intro z ez
    obtain ⟨b,⟨B,h,_,_⟩,_,m,n⟩ := hc _ _ e ez
    exact (map_at h.graph (show M.atPair b x z from n)).symm.trans
      (map_at h.graph (show M.atPair b x y from m))
  have hr : M.Map r A P.carrier := by
    constructor
    · intro p hp
      obtain ⟨b,⟨B,h,_,_⟩,_,m,_⟩ := hc _ _ hp hp
      obtain ⟨x,hx,rfl⟩ := h.graph.1 _ m
      have e : M.atPair r x (M.app b x) := hp
      exact ⟨x,(dom e).1,by rw [eq e]⟩
    · intro x hx
      obtain ⟨y,hy⟩ := ((hA _).mp hx).2
      rw [eq hy]
      exact ⟨(dom hy).2.1,hy⟩
  have both (x y) (hx : M.mem x A) (hy : M.mem y A) :
      ∃ B b, Action G P B b ∧ M.mem x B ∧ M.mem y B ∧
        ∀ z, M.mem z B → M.mem z A ∧ M.app r z = M.app b z := by
    obtain ⟨b,⟨B,h,_,_⟩,le,m,n⟩ := hc _ _ (hr.2 _ hx).2 (hr.2 _ hy).2
    refine ⟨B,b,h,(pair_domain h.graph (show M.atPair b x (M.app r x) from m)).1,
      (pair_domain h.graph (show M.atPair b y (M.app r y) from n)).1,?_⟩
    intro z hz
    have e : M.atPair r z (M.app b z) := le _ (h.graph.2 _ hz).2
    exact ⟨(dom e).1,eq e⟩
  obtain ⟨p,hp⟩ := ne
  obtain ⟨b,⟨B,h,_,_⟩,le,_,_⟩ := hc _ _ hp hp
  have id : M.atPair r G.id (M.app b G.id) := le _ (h.graph.2 _ h.sub.2.1).2
  refine ⟨A,⟨⟨fun _ hx => ((hA _).mp hx).1,(dom id).1,?_,?_⟩,hr,(eq id).trans h.unit,?_,?_⟩,
    fun _ _ e => (dom e).2.2,?_⟩
  · intro x hx
    obtain ⟨_,_,v,m,_,f⟩ := both _ _ hx hx
    exact (f _ (v.sub.2.2.1 _ m)).1
  · intro x y hx hy
    obtain ⟨_,_,v,m,n,f⟩ := both _ _ hx hy
    exact (f _ (v.sub.2.2.2 _ _ m n)).1
  · intro x y hx hy
    obtain ⟨_,_,v,m,n,f⟩ := both _ _ hx hy
    rw [(f _ m).2,(f _ n).2,(f _ (v.sub.2.2.2 _ _ m n)).2,v.mul _ _ m n]
  · intro x y z hx hy hz e
    obtain ⟨_,_,v,m,n,f⟩ := both _ _ hx hy
    rw [(f _ m).2,(f _ n).2] at e
    exact v.free _ _ _ m n hz e
  · obtain ⟨t,ht⟩ := M.relate A r (M.env r)
      (fun s => ∃ y, s 1 = M.ordered (s 0) y) (by sets16410)
    apply disjoint_codes ht (fun x hx => ⟨_,(hr.2 _ hx).2,_,rfl⟩)
    rintro _ _ _ _ _ _ ⟨_,e⟩ ⟨_,e'⟩
    exact (ordered_inj (M := M) (e.symm.trans e')).1

def Stages (G P : GroupCode M) (U X R i : M.obj) :=
  ∀ j, M.mem j i → ∃ b a, Slice M X R j b ∧ Prefix M X R j a ∧
    M.sub a b ∧ Admissible G P U b

theorem Stages.common (hs : Stages G P U X R i) (ho : M.Ordinal i)
    (hr : Prefix M X R i r) : Common G P U r := by
  intro p q hp hq
  obtain ⟨m,j,hj,ej⟩ := (hr _).mp hp
  obtain ⟨n,k,hk,ek⟩ := (hr _).mp hq
  obtain ⟨l,hl,hjl,hkl⟩ : ∃ l, M.mem l i ∧ (j = l ∨ M.mem j l) ∧ (k = l ∨ M.mem k l) := by
    rcases ho.2.2 _ _ hj hk with e|e|e
    · exact ⟨k,hk,.inl e,.inl rfl⟩
    · exact ⟨k,hk,.inr e,.inl rfl⟩
    · exact ⟨j,hj,.inl rfl,.inr e⟩
  obtain ⟨b,a,hb,ha,le,v⟩ := hs l hl
  have lift {x t} (hx : M.mem x X) (e : M.atPair R t x) (h : t = l ∨ M.mem t l) :
      M.mem x b := by
    rcases h with rfl|h
    · exact (hb _).mpr ⟨hx,e⟩
    · exact le _ ((ha _).mpr ⟨hx,t,h,e⟩)
  exact ⟨b,v,fun _ e => (hr _).mpr ⟨((hb _).mp e).1,l,hl,((hb _).mp e).2⟩,
    lift m ej hjl,lift n ek hkl⟩

theorem Stages.size (hs : Stages G P U X R i) (hi : M.mem i M.omegaOne)
    (hr : Prefix M X R i r) : M.AtMost r M.omega := by
  apply prefix_bound (omega_inf M) (below_one (M := M) hi) hr
  intro j hj b hb
  obtain ⟨c,_,hc,_,_,A,a,h,_⟩ := hs _ hj
  have eq : b = c := M.laws.ext _ _ fun z => (hb _).trans (hc _).symm
  subst b
  exact trans (M := M) (graph_size a.graph) h

end IU16410.Spectrum
