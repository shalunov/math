import S223Remainder
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO

def Labels (B : M.obj) (n : N M) (y : Real M) :=
  (∀ d, M.mem d B ↔ ∃ i, i < n ∧ degree (stripe y i) = d) ∧
  ∀ i j, i < n → j < n → degree (stripe y i) = degree (stripe y j) → i = j

theorem labelsD {B : Γ → M.obj} {y : Γ → Real M} (n : N M)
    (v : V A B) (w : RV A y) : D A (fun t => Labels (B t) n (y t)) := by
  unfold Labels
  repeat' first | with_reducible apply stripeD | cp223step
  all_goals exact w.up.up

theorem labels_exist (ad : AD M) {B : M.obj} (f : FiniteIn M B) (h : DegreeSet M B)
    (v : card M B = n) : ∃ y, Labels B n y := by
  obtain rfl := v
  obtain ⟨e,p,q⟩ := size_bijection (card_spec f)
  let R := fun i y => i < card M B → degree y = read M e i.v
  have d : IU821FO.ChoiceDef M R := by
    intro Γ A i y u w
    exact (u.lt (Num.const _)).imp (V.eq (V.degree w) (by fo))
  have existsR (i : N M) : ∃ y, R i y := by
    by_cases a : i < card M B
    · obtain ⟨z,hz⟩ := h _ ((p _).mpr ⟨i,a,rfl⟩)
      exact ⟨z,fun _ => hz⟩
    exact ⟨view M M.empty,fun w => (a w).elim⟩
  obtain ⟨T,k⟩ := IU821FO.real_choice ad d existsR
  let r := fun j => IU821FO.entry M T (asN M j)
  have dr : RV (base M) r := IU821FO.entryD (V.const T) (Num.norm (V.root _))
  obtain ⟨y,b⟩ := sample_onto (Path.id_emb M) (rows_rowsOf dr)
  have a (i) (hi : i < card M B) : degree (stripe y i) = read M e i.v := by
    have s := sample_at i.ok (Path.ident M) y
    rw [serial,Path.ident_at i.ok,asN_v,b,row_rowsOf dr i.ok] at s
    unfold r at s
    rw [asN_v] at s
    rw [← s]
    exact k i hi
  refine ⟨y,fun z => ?_,fun i j hi hj eq => q i j hi hj ?_⟩
  · rw [p]
    exact ⟨fun ⟨i,hi,u⟩ => ⟨i,hi,(a i hi).trans u⟩,
      fun ⟨i,hi,u⟩ => ⟨i,hi,(a i hi).symm.trans u⟩⟩
  rwa [a i hi,a j hj] at eq

def Correct (H : M.obj) (x : Real M) (n : N M) (z y : Real M) :=
  card M (out H x z) = n → Labels (out H x z) n y

theorem correctD (H : M.obj) (x : Real M) (n : N M)
    {z y : Γ → Real M} (hz : RV A z) (hy : RV A y) :
    D A (fun t => Correct H x n (z t) (y t)) := by
  have k : V A (fun t => out H x (z t)) := by unfold out; cp223
  exact ((d_card k).eq (Num.const n)).imp (labelsD n k hy)

theorem choose_labels (ad : AD M) (h : unary M H) (x : Real M) (n : N M) :
    ∃ G, ∃ C E : Real M, IU821FO.Borel G C ∧ IU821FO.Small E ∧
      ∀ z y, ¬ IU821FO.AllOpen E z → IU821FO.Rel G z y → Correct H x n z y := by
  let D₀ := fun b => ∃ z y : Real M, b = M.ordered z.v y.v ∧ Correct H x n z y
  have d : D (base M) D₀ := by
    unfold D₀
    repeat' first | with_reducible apply correctD | cp223step
  obtain ⟨R,r⟩ := sep (M.power (M.power (M.power M.omega))) d
  have t : IU821FO.Typed M R := by
    intro b hb
    obtain ⟨z,y,v,_⟩ := ((r b).mp hb).2
    exact ⟨z,y,v⟩
  have l : IU821FO.Total M R := by
    intro z
    have w : ∃ y, Correct H x n z y := by
      by_cases e : card M (out H x z) = n
      · obtain ⟨y,m⟩ := labels_exist ad (h _).1 (h _).2 e
        exact ⟨y,fun _ => m⟩
      exact ⟨x,fun u => (e u).elim⟩
    obtain ⟨y,m⟩ := w
    exact ⟨y,(r _).mpr ⟨IU821FO.pair_bound ((M.power_spec _ _).mpr z.sub)
      ((M.power_spec _ _).mpr y.sub),z,y,rfl,m⟩⟩
  obtain ⟨G,C,E,b,s,g⟩ := (IU821FO.printed_local_selection_821 M ad R t l).1
  refine ⟨G,C,E,b,s,?_⟩
  intro z y a v
  obtain ⟨z',y',eq,u⟩ := ((r _).mp (g z y a v)).2
  obtain ⟨p,q⟩ := op_inj (M:=M) eq
  rwa [Real.ext p,Real.ext q]

end IU223FO.Slice
