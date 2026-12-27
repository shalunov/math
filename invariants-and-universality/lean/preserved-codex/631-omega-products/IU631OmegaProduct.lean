import IU632Data
import IU632Schroeder

/-! The exact internal countable-tag absorption used in
Choice-on-Quotients.tex, Theorem 6.3.1, lines 373–375.
All sets, graphs and indices are internal to the same arbitrary ZF model. -/
open IU16410 IU823FO IU823FO.TraceP Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u

set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

private def markedFn (x : Real M) (t : N M) (i : N M) : N M :=
  if i = cp (lo i) (hi i) then
    if hi i = 0 then bit x (lo i) else if hi i = S t then 1 else 0
  else 0

private def markedTape (x : Real M) (t : N M) : Real M := tape (markedFn x t)

private theorem markedV {x : Γ → Real M} {t : Γ → N M} (hx : RV A x) (ht : Num A t) :
    FnV A (fun a => markedFn (x a) (t a)) := by
  let i := Num.norm (V.last A)
  exact Num.cond (Num.eq i (i.lo.cp i.hi))
    (Num.cond (Num.eq i.hi (Num.const 0)) (hx.up.bit.call i.lo)
      (Num.cond (Num.eq i.hi ht.up.s) (Num.const 1) (Num.const 0))) (Num.const 0)

private theorem markedBit (x : Real M) (t i : N M) :
    bit (markedTape x t) i = markedFn x t i := by
  rw [markedTape,((markedV (A:=base M) (RV.const x) (Num.const t)).internal M.empty).bit_tape]
  unfold markedFn
  split
  · split
    · rcases bit_cases x (lo i) with h|h <;> rw [h] <;> simp [IU823FO.bool,nz]
    · split <;> simp [IU823FO.bool,nz]
  · simp [IU823FO.bool]

private theorem bitZero (x : Real M) (t i : N M) :
    bit (markedTape x t) (cp i 0) = bit x i := by
  simp [markedBit,markedFn]

private theorem bitTag (x : Real M) (t j i : N M) :
    bit (markedTape x t) (cp i (S j)) = if j = t then 1 else 0 := by
  rw [markedBit]
  have hs : S j = S t ↔ j = t := ⟨injS,congrArg S⟩
  simp [markedFn,sn,hs]

private theorem markedE0 (x y : Real M) (t s : N M) :
    E0 (markedTape x t) (markedTape y s) ↔ E0 x y ∧ t = s := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨⟨k,fun i hi => ?_⟩,?_⟩
    · simpa only [bitZero] using hk (cp i 0) (ll hi (cpL i 0))
    · have h := hk (cp k (S t)) (cpL k (S t))
      simp only [bitTag,ite_true] at h
      by_cases e : t = s
      · exact e
      · simp [e] at h
        exact (nz h).elim
  · rintro ⟨⟨k,hk⟩,rfl⟩
    refine ⟨cp k 0,fun j hj => ?_⟩
    rw [markedBit,markedBit]
    unfold markedFn
    split
    · rename_i he
      split
      · rename_i hz
        apply hk
        exact (total _ _).resolve_right fun h => nlt hj (by
          have h' : plus (lo j) 0 < plus k 0 := by simpa only [p0] using h
          rw [he,hz]
          exact cp_lt h')
      · rfl
    · rfl

/-- The actual internal Kuratowski product of the quotient and omega. -/
def OmegaProduct (M : Model.{u}) (P : M.obj) : Prop :=
  ∀ p, M.mem p P ↔ product M.mem (quot M) M.omega p

theorem omega_product_exists (M : Model.{u}) : ∃ P, OmegaProduct M P := by
  let u := M.sUnion (M.pair (quot M) M.omega)
  obtain ⟨P,h⟩ := sep (M:=M) (M.power (M.power u))
    (p:=product M.mem (quot M) M.omega) (by
      unfold product
      simp only [op_iff]
      fo)
  refine ⟨P,fun p => (h p).trans ⟨And.right,?_⟩⟩
  rintro ⟨a,i,ha,hi,hp⟩
  refine ⟨?_,a,i,ha,hi,hp⟩
  rw [(op_iff M _ _ _).mp hp]
  have au : M.mem a u := (M.union_spec _ _).mpr
    ⟨quot M,(M.pair_spec _ _ _).mpr (.inl rfl),ha⟩
  have iu : M.mem i u := (M.union_spec _ _).mpr
    ⟨M.omega,(M.pair_spec _ _ _).mpr (.inr rfl),hi⟩
  apply (M.power_spec _ _).mpr
  intro p hp
  change M.mem p (M.pair (M.pair a a) (M.pair a i)) at hp
  rcases (M.pair_spec _ _ _).mp hp with rfl|rfl
  · apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> exact au
  · apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl
    · exact au
    · exact iu

private def MarkerGraph (M : Model.{u}) (p q : M.obj) : Prop :=
  ∃ (x : Real M) (i : N M), p = M.ordered (cls x) i.v ∧ q = cls (markedTape x i)

private theorem markerGraphDef (M : Model.{u}) :
    D (base M).up (fun a => MarkerGraph M a.1 a.2) := by
  unfold MarkerGraph
  apply D.exR
  apply D.exN
  apply D.and
  · exact (V.root M).up.up.up.eq ((v_cls (RV.view (V.last (base M).up))).up.ord
      (Num.norm (V.last (base M).up.up)).v)
  · exact (V.last (base M)).up.up.eq (v_cls
      ((markedV (RV.view (V.last (base M).up)).up (Num.norm (V.last (base M).up.up))).tape))

private theorem markerGraph_value (x : Real M) (i : N M) :
    pick M.empty (MarkerGraph M (M.ordered (cls x) i.v)) = cls (markedTape x i) := by
  apply pick_spec (p:=MarkerGraph M (M.ordered (cls x) i.v)) ⟨x,i,rfl,rfl⟩
  rintro _ ⟨y,j,h,rfl⟩
  obtain ⟨a,b⟩ := op_inj h
  exact (cls_eq _ _).mpr ((markedE0 y x j i).mpr
    ⟨(cls_eq _ _).mp a.symm,(N.ext b).symm⟩)

/-- A selector-free injection into the original internal E₀ quotient. -/
theorem omega_product_embeds {P : M.obj} (hp : OmegaProduct M P) :
    Embeds M P (quot M) := by
  let F := fun p => pick M.empty (MarkerGraph M p)
  have rep (p) (hm : M.mem p P) : ∃ (x : Real M) (i : N M),
      p = M.ordered (cls x) i.v := by
    obtain ⟨q,i,hq,hi,e⟩ := (hp p).mp hm
    obtain ⟨x,rfl⟩ := (mem_quot M _).mp hq
    exact ⟨x,⟨i,hi⟩,(op_iff M _ _ _).mp e⟩
  have hv (p) (hm : M.mem p P) : M.mem (F p) (quot M) := by
    obtain ⟨x,i,rfl⟩ := rep p hm
    change M.mem (pick M.empty (MarkerGraph M (M.ordered (cls x) i.v))) (quot M)
    rw [markerGraph_value]
    exact (mem_quot M _).mpr ⟨_,rfl⟩
  obtain ⟨f,g,v⟩ := graph_exists_on P (B:=fun q => M.mem q (quot M))
    (V.pick (r:=MarkerGraph M) (V.const M.empty) (markerGraphDef M)) hv
  refine ⟨f,g,?_⟩
  intro p q a b e
  rw [read_spec g (v p a),read_spec g (v q b)] at e
  obtain ⟨x,i,rfl⟩ := rep p a
  obtain ⟨y,j,rfl⟩ := rep q b
  rw [markerGraph_value,markerGraph_value] at e
  obtain ⟨h,rfl⟩ := (markedE0 x y i j).mp ((cls_eq _ _).mp e)
  rw [(cls_eq _ _).mpr h]

/-- The reverse inclusion uses the one fixed zero tag. -/
theorem embeds_omega_product {P : M.obj} (hp : OmegaProduct M P) :
    Embeds M (quot M) P := by
  let F := fun q => M.ordered q M.empty
  have hv (a) (h : M.mem a (quot M)) : M.mem (F a) P :=
    (hp _).mpr ⟨a,M.empty,h,M.infinity.1.1,(op_iff M _ _ _).mpr rfl⟩
  obtain ⟨f,g,v⟩ := graph_exists_on (quot M) (B:=fun q => M.mem q P) ((V.root M).ord (V.const M.empty)) hv
  refine ⟨f,g,?_⟩
  intro p q a b e
  rw [read_spec g (v p a),read_spec g (v q b)] at e
  exact (op_inj e).1

/-- Sharp countable-tag absorption in the exact internal model, without AD. -/
theorem omega_product_equinumerous (M : Model.{u}) :
    ∃ P, OmegaProduct M P ∧ Equinumerous M P (quot M) := by
  obtain ⟨P,h⟩ := omega_product_exists M
  exact ⟨P,h,schroeder (omega_product_embeds h) (embeds_omega_product h)⟩

end InvariantsUniversality.Chapter6.InternalJ
