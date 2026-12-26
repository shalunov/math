import MBV.FilPlainHost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 90000
noncomputable section
universe u
namespace MixedBV.Plain
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ k : Cardinal.{u}}
local notation "I" => CardTail ρ k true
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B

/-- Test an equality on a cover of the context. -/
theorem on_cover {T : Type u} {c r s : B} {f : T → B} (h : c ≤ ⨆ t, f t)
    (step : ∀ t (d : B), d ≤ c → d ≤ f t → d ⊓ r = d ⊓ s) : c ⊓ r = c ⊓ s := by
  have e : (⨆ t, c ⊓ f t) = c := by rw [← inf_iSup_eq,inf_eq_left.mpr h]
  rw [← e,iSup_inf_eq,iSup_inf_eq]
  exact iSup_congr fun t => step t _ inf_le_left inf_le_right

theorem subcontext {c d r s : B} (hd : d ≤ c) (h : c ⊓ r = c ⊓ s) :
    d ⊓ r = d ⊓ s := by
  simpa only [← inf_assoc,inf_eq_left.mpr hd] using congrArg (d ⊓ ·) h

variable {hr : ℵ₀ ≤ ρ} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
  {D : Data P ρ k} {F : GuestFilter (P := P) G k hr}
  {i j : CardTail ρ k true}

def source (G : BooleanSimpleGraph B V) {i : I} (t : PartialLabels P V (Slot i)) : N :=
  (t.traceGraph G).readGraph (ordLabel (entry i).ord)

/-- The padded chart on the walk cut and its independent embedding in the receiver. -/
structure Chart (D : Data P ρ k) (F : GuestFilter (P := P) G k hr) (i : I) where
  t : PartialLabels P V (Slot i)
  exactCut : ∀ x, (⨆ u, t.a u x) = F.cut (entry i) x
  E : N
  emb : EmbeddingAt (ordLabel (entry i).ord) ⊤ (source G (i := i) t) (D.U i) E
  f : Slot i → Slot i → B
  func : Functional f
  eq : ∀ u y, ⊤ ⊓ f u y = ⊤ ⊓ assignedPairRead (ordLabel (entry i).ord) E u
    (check (ordLabel (entry i).ord y))

namespace Chart
theorem make (D : Data P ρ k) (F : GuestFilter (P := P) G k hr) (i : I) :
    Nonempty (Chart D F i) := by
  obtain ⟨t,cut⟩ := chart_of_short (F.size (r := entry i) (aleph0_le_aleph _))
  have actual : GraphAt (ordLabel (entry i).ord) ⊤ (source G (i := i) t) :=
    graph_actual (ordLabel_inj _) (t.traceGraph G)
  obtain ⟨E,h⟩ := (D.universal i).2 _ _ actual
  obtain ⟨f,ff,eq⟩ := h.table (ordLabel_inj _)
  exact ⟨⟨t,cut,E,h,f,ff,eq⟩⟩

variable (C : Chart D F i)

theorem read {d : B} {x y : V} {u v : Slot i} (hx : d ≤ C.t.a u x) (hy : d ≤ C.t.a v y) :
    d ⊓ entryBit (entry i) (source G (i := i) C.t) u v = d ⊓ G.bit x y := by
  rw [entryBit,source,BooleanSimpleGraph.readGraph,ground_graphMatrix_read _ (ordLabel_inj _)]
  exact C.t.trace_on G hx hy

theorem actual (u z : Slot i) :
    C.f u z = assignedPairRead (ordLabel (entry i).ord) C.E u (check (ordLabel (entry i).ord z)) := by
  simpa only [top_inf_eq] using C.eq u z

theorem injective (u v z : Slot i) (ne : u ≠ v) : Disjoint (C.f u z) (C.f v z) := by
  apply disjoint_iff_inf_le.mpr
  have h := C.emb.injective u v ne (check (ordLabel (entry i).ord z)) (check (ordLabel (entry i).ord z))
  rw [beq_refl,compl_top,top_inf_eq,← C.actual,← C.actual] at h
  exact h

theorem same {d : B} {x y : V} {u v a b : Slot i}
    (hx : d ≤ C.t.a u x) (hy : d ≤ C.t.a v y) (ha : d ≤ C.f u a) (hb : d ≤ C.f v b) :
    d ⊓ G.bit x y = d ⊓ entryBit (entry i) (D.U i) a b := by
  have h := C.emb.signs u v (check (ordLabel (entry i).ord a)) (check (ordLabel (entry i).ord b))
  dsimp only at h
  rw [top_inf_eq,← C.actual,← C.actual] at h
  exact (C.read hx hy).symm.trans (subcontext (le_inf ha hb) h)

#print axioms make
#print axioms read
#print axioms actual
#print axioms injective
#print axioms same
end Chart

/-- A common choice of injection into the later receiver, together with one
preimage for each earlier slot. -/
structure Address (A : Chart D F i) (C : Chart D F j) (lt : entry i < entry j) where
  pick : Slot j → B
  all : (⨆ a, pick a) = ⊤
  single : ∀ a b, a ≠ b → Disjoint (pick a) (pick b)
  pre : Slot i → Slot i → B
  func : Functional pre
  induced : ∀ {d : B} {x y : V} {u : Slot i} {v a w z : Slot j} {p : Slot i},
    d ≤ A.t.a u x → d ≤ C.t.a v y → d ≤ C.f v z →
    d ≤ pick a → d ≤ pre u p → d ≤ D.e i j lt a p w →
    d ⊓ G.bit x y = d ⊓ entryBit (entry j) (D.U j) w z

theorem address (A : Chart D F i) (C : Chart D F j) (lt : entry i < entry j) :
    Nonempty (Address A C lt) := by
  let : Nonempty (Slot j) := slot_nonempty j
  have more (x : V) : (⨆ u, A.t.a u x) ≤ ⨆ v, C.t.a v x := by
    rw [A.exactCut,C.exactCut]
    exact F.grows lt.le x
  obtain ⟨m,fm,agree⟩ := chart_transfer A.t C.t more
  obtain ⟨pick,tot,single,pre,func,sign⟩ :=
    (D.bank i j lt).apply C.emb C.func C.eq fm
  refine ⟨⟨pick,tot,single,pre,func,?_⟩⟩
  intro d x y u v a w z p hx hy hz ha hp hw
  apply on_cover (hx.trans ((le_iSup (fun l => A.t.a l x) u).trans (more x)))
  intro r c hc hrx
  have hm : c ≤ m u r := (le_inf (hc.trans hx) hrx).trans (agree u x r)
  have h := (sign a u p w r).2 v z
  have key : c ≤ ⊤ ⊓ (pick a ⊓ pre u p ⊓ D.e i j lt a p w) ⊓ m u r ⊓ C.f v z :=
    le_inf (le_inf (le_inf le_top (hc.trans (le_inf (le_inf ha hp) hw))) hm) (hc.trans hz)
  exact (C.read hrx (hc.trans hy)).symm.trans (subcontext key h)

#print axioms address
end MixedBV.Plain
end
