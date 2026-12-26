import IU622LocalRanks
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal
variable {W I : M.obj}

theorem mem_rank (h : IU622.WellOrders (native M) W I) {x : M.obj} (hx : M.mem x I)
    (z : M.obj) : M.mem z (rank M W x) ↔ ∃ y, M.atPair W y x ∧ z = rank M W y := by
  obtain ⟨a,c⟩ := exists_rank h hx
  have e : rank M W x = a := pick_spec c (fun _ k => rank_unique h k c)
  obtain ⟨F,f,t⟩ := c
  rw [e,t]
  exact ⟨fun ⟨y,hy,p⟩ => ⟨y,hy,p.trans (stage_rank h f hy).symm⟩,
    fun ⟨y,hy,p⟩ => ⟨y,hy,p.trans (stage_rank h f hy)⟩⟩

theorem rank_lt (h : IU622.WellOrders (native M) W I) {x y : M.obj}
    (e : M.atPair W x y) : M.mem (rank M W x) (rank M W y) :=
  (mem_rank h (endpoints h e).2 _).mpr ⟨x,e,rfl⟩

theorem rank_inj (h : IU622.WellOrders (native M) W I) {x y : M.obj}
    (hx : M.mem x I) (hy : M.mem y I) (e : rank M W x = rank M W y) : x = y := by
  rcases h.2.2.1 _ _ hx hy with u|u|u
  · exact u
  · exact (no_self M _ (show M.mem (rank M W y) (rank M W y) by
      have k := rank_lt h u; rwa [e] at k)).elim
  · exact (no_self M _ (show M.mem (rank M W x) (rank M W x) by
      have k := rank_lt h u; rwa [← e] at k)).elim

def indexOf (M : Model.{u}) (I W z : M.obj) :=
  pick M.empty (fun x => M.mem x I ∧ rank M W x = z)

theorem vIndex (I W : M.obj) (z : V A f) :
    V A (fun t => indexOf M I W (f t)) := by
  unfold indexOf
  apply V.pick (r:=fun t x => M.mem x I ∧ rank M W x = f t) (V.const _)
  apply D.and
  · fo
  apply V.eq
  · apply vRank; fo
  exact z.up

theorem index_rank (h : IU622.WellOrders (native M) W I) {x : M.obj} (hx : M.mem x I) :
    indexOf M I W (rank M W x) = x :=
  pick_spec (p:=fun y => M.mem y I ∧ rank M W y = rank M W x)
    ⟨hx,rfl⟩ (fun _ k => rank_inj h k.1 hx k.2)

theorem index_ordinal (h : IU622.WellOrders (native M) W I) :
    ∃ J, M.Ordinal J ∧ (∀ j, M.mem j J → M.mem (indexOf M I W j) I) ∧
      ∀ x, M.mem x I → M.mem (rank M W x) J := by
  obtain ⟨J,r⟩ := IU823FO.replace I (f:=rank M W) (vRank W (V.root M))
  refine ⟨J,⟨?_,?_,?_⟩,?_,fun x hx => (r _).mpr ⟨x,hx,rfl⟩⟩
  · intro a ha z hz
    obtain ⟨x,hx,rfl⟩ := (r _).mp ha
    obtain ⟨y,hy,e⟩ := (mem_rank h hx _).mp hz
    exact (r _).mpr ⟨y,(endpoints h hy).1,e⟩
  · intro a ha z hz u hu
    obtain ⟨x,hx,rfl⟩ := (r _).mp ha
    obtain ⟨y,hy,rfl⟩ := (mem_rank h hx _).mp hz
    obtain ⟨b,hb,e⟩ := (mem_rank h (endpoints h hy).1 _).mp hu
    exact (mem_rank h hx _).mpr ⟨b,h.2.2.2.1 _ _ _ hb hy,e⟩
  · intro a b ha hb
    obtain ⟨x,hx,rfl⟩ := (r _).mp ha
    obtain ⟨y,hy,rfl⟩ := (r _).mp hb
    rcases h.2.2.1 _ _ hx hy with rfl|e|e
    · exact .inl rfl
    · exact .inr (.inl (rank_lt h e))
    · exact .inr (.inr (rank_lt h e))
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := (r _).mp hj
    rwa [index_rank h hx]

/-- Reindex a set of exceptional boards from the given well-order to
an internal ordinal. The family is definable with arbitrary parameters. -/
theorem indexed_boards (ad : AD M) (h : IU622.WellOrders (native M) W I)
    (n : N M) (E : M.obj → M.obj) (d : V (base M) E)
    (small : ∀ x, M.mem x I → Residual M n.v M.empty (fun p => ¬ M.mem p (E x))) :
    Residual M n.v M.empty (fun p => ∀ x, M.mem x I → ¬ M.mem p (E x)) := by
  obtain ⟨J,hJ,toI,toJ⟩ := index_ordinal h
  obtain ⟨u,_,hu⟩ := map_exists n.v (f:=id) (V.root M)
  have inj : Injects M n.v u := fun i j hi hj e => (hu i hi).symm.trans (e.trans (hu j hj))
  have nat : ∀ i, M.mem i n.v → M.mem (read M u i) M.omega := by
    intro i hi
    rw [hu i hi]
    exact IU622.nat_sub (zf M) _ n.ok i hi
  obtain ⟨f,_,hf⟩ := map_exists I d
  let B := fun j => read M f (indexOf M I W j)
  have db : V (base M) B := (V.const f).rd (vIndex I W (V.root M))
  have per (j) (hj : M.mem j J) : Residual M n.v M.empty (fun p => ¬M.mem p (B j)) := by
    unfold B
    rw [hf _ (toI _ hj)]
    exact small _ (toI _ hj)
  have all := unite_intrinsic hJ (internal_Unite ad inj nat) B db per
  apply all.mono
  intro p _ hp x hx
  have t := hp _ (toJ x hx)
  unfold B at t
  rwa [index_rank h hx,hf x hx] at t

end IU622Join
