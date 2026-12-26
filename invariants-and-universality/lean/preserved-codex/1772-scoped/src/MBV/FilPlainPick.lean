import MBV.FilPlainChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 150000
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

variable {hr : ℵ₀ ≤ ρ} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
  {D : Data P ρ k} {F : GuestFilter (P := P) G k hr}
  {i j : CardTail ρ k true}

/-- Select the vector indices for the active coordinates. The other rows
are filled with a fixed slot. -/
theorem vector_choice (v : VectorBank P I (entry i)) (active : I → Prop)
    (r : ∀ j, active j → Slot i → B)
    (tot : ∀ j h, (⨆ a, r j h a) = ⊤)
    (single : ∀ j h a b, a ≠ b → Disjoint (r j h a) (r j h b)) :
    ∃ use : Slot i → B, (⨆ z, use z) = ⊤ ∧
      ∀ z j (h : active j) a, use z ⊓ v.table z j a ≤ r j h a := by
  obtain ⟨a⟩ := slot_nonempty i
  let R (j : I) := if h : active j then r j h else fun z => if z = a then (⊤ : B) else ⊥
  have good : Functional R := by
    constructor
    · intro j
      by_cases h : active j
      · rw [show R j = r j h from dite_eq_left h]
        exact tot j h
      · exact top_unique (le_iSup_of_le a (by simp [R,h]))
    · intro j x y ne
      by_cases h : active j
      · rw [show R j = r j h from dite_eq_left h]
        exact single j h x y ne
      · rcases eq_or_ne x a with rfl|hx
        · simp [R,h,ne.symm]
        · simp [R,h,hx]
  obtain ⟨pick,full,_,_,eq⟩ := v.cover R good
  refine ⟨pick,full,fun z j h b => ?_⟩
  rw [eq,show R j = r j h from dite_eq_left h]
  exact inf_le_right

/-- Read a table by a disjoint row on a context deciding its index. -/
theorem row_eval {T : Type u} {R : T → B} {d : B}
    (single : ∀ x y, x ≠ y → Disjoint (R x) (R y)) (w : T)
    (hw : d ≤ R w) (F : T → B) :
    d ⊓ (⨆ z, R z ⊓ F z) = d ⊓ F w :=
  subcontext hw (GlobalCover.on_piece single F w)

/-- All the chart and address choices for a single guest. -/
structure Plan (D : Data P ρ k) (F : GuestFilter (P := P) G k hr) where
  chart : ∀ i : I, Chart D F i
  addr : ∀ i j h, Address (chart i) (chart j) h
  common : ∀ i : I, Slot i → B
  allCommon : ∀ i, (⨆ a, common i a) = ⊤
  getCommon : ∀ j a i h b,
    common j a ⊓ (D.vectors j).table a i b ≤ (addr i j h).pick b
  preimage : ∀ i : I, Slot i → Slot i → B
  allPre : ∀ i u, (⨆ p, preimage i u p) = ⊤
  getPre : ∀ i u p j h a,
    preimage i u p ⊓ (D.vectors i).table p j a ≤ (addr i j h).pre u a

theorem plan (D : Data P ρ k) (F : GuestFilter (P := P) G k hr) :
    Nonempty (Plan D F) := by
  let C (i : I) := Classical.choice (Chart.make D F i)
  let addr (i j : I) (h : entry i < entry j) := Classical.choice (address (C i) (C j) h)
  choose common full get using fun j : I =>
    vector_choice (i := j) (D.vectors j) (fun i => entry i < entry j)
      (fun i h => (addr i j h).pick) (fun i h => (addr i j h).all)
      (fun i h => (addr i j h).single)
  choose pre all read using fun (i : I) (u : Slot i) =>
    vector_choice (i := i) (D.vectors i) (fun j => entry i < entry j)
      (fun j h => (addr i j h).pre u) (fun j h => (addr i j h).func.1 u)
      (fun j h => (addr i j h).func.2 u)
  exact ⟨⟨C,addr,common,full,get,pre,all,read⟩⟩

namespace Plan
variable (R : Plan D F)

/-- On the chosen labels, the nested address lookup is precisely the
adjacency test made by the later embedding. -/
theorem cross {x y : V} {h : entry i < entry j} {a : Label i} {b : Label j}
    {u : Slot i} {v : Slot j} {d : B}
    (hx : d ≤ (R.chart i).t.a u x) (hy : d ≤ (R.chart j).t.a v y)
    (hz : d ≤ (R.chart j).f v b.1)
    (hc : d ≤ R.common j b.2.2.1) (hp : d ≤ R.preimage i u a.2.2.2) :
    d ⊓ G.bit x y = d ⊓ D.cross h a b := by
  have total (i : I) (z : Slot i) (l : I) : (⨆ w, (D.vectors i).table z l w) = ⊤ :=
    ((D.vectors i).rows z).1 l
  apply on_cover (le_top.trans_eq (total j b.2.2.1 i).symm)
  intro t c cd ct
  apply on_cover (le_top.trans_eq (total i a.2.2.2 j).symm)
  intro p e ec ep
  apply on_cover (le_top.trans_eq (((D.bank i j h).1 t).1 p).symm)
  intro w q qe qw
  have qc := qe.trans ec
  have qd := qc.trans cd
  have pick := (le_inf (qd.trans hc) (qc.trans ct)).trans (R.getCommon j b.2.2.1 i h t)
  have pre := (le_inf (qd.trans hp) (qe.trans ep)).trans (R.getPre i u a.2.2.2 j h p)
  have sign := (R.addr i j h).induced (qd.trans hx) (qd.trans hy) (qd.trans hz) pick pre qw
  unfold Data.cross
  rw [row_eval (((D.vectors j).rows b.2.2.1).2 i) t (qc.trans ct),
      row_eval (((D.vectors i).rows a.2.2.2).2 j) p (qe.trans ep),
      row_eval (((D.bank i j h).1 t).2 p) w qw]
  exact sign

#print axioms cross
end Plan
#print axioms vector_choice
#print axioms row_eval
#print axioms plan
end MixedBV.Plain
end
