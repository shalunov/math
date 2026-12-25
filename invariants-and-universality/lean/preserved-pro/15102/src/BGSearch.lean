import BGVal
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {D : Type} [CommGroup D] {T : Set Law} {n : ℕ}
variable (H : (Fin (n+1) → Labels) → Palette T ℵ₀ (n+1) D)
variable {r : ℕ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _
local instance (priority := 2000) : DecidableEq Labels := fun _ _ => Classical.propDecidable _

def goodList (v : Fin r → Labels) (L : List (Piece T n r)) :=
  ∀ p ∈ L, p.cost H v ≠ none

def total (v : Fin r → Labels) (L : List (Piece T n r)) :=
  (L.map (fun p => (p.cost H v).getD 1)).prod

def pieces (L : List (Piece T n r)) := (L.map Subtype.val).prod

theorem valid_list {v : Fin r → Labels} (hv : Function.Injective v)
    (L : List (Piece T n r)) (h : goodList H v L) :
    letters (readers T ℵ₀ H) (expand T ℵ₀ v (pieces L)) =
      donor (readers T ℵ₀ H) (total H v L) := by
  induction L with
  | nil => simp [pieces,total]
  | cons p L ih =>
    have e := h p (List.mem_cons_self ..)
    have he : p.cost H v = some ((p.cost H v).getD 1) := by
      cases hh : p.cost H v with
      | none => contradiction
      | some _ => rfl
    rw [show pieces (p::L) = p.val * pieces L from rfl,
      show total H v (p::L) = (p.cost H v).getD 1 * total H v L from rfl,map_mul,map_mul,
      map_mul,(p.cost_iff H hv _).mp he,ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

theorem list_for_kernel (hc : centralLayer (Local.{0} T ℵ₀ r) (n+1) = ⊥)
    {v : Fin r → Labels} (hv : Function.Injective v)
    {x : Local T ℵ₀ r} (hx : expand T ℵ₀ v x ∈ (lower (readers T ℵ₀ H)).ker) :
    ∃ L : List (Piece T n r), pieces L = x ∧ goodList H v L := by
  let Ω := readers T ℵ₀ H
  let K := (lower Ω).ker.comap (expand T ℵ₀ v)
  have hk : (cuts T ℵ₀ (Fin r)).Invariant K := by
    intro S w hw
    obtain ⟨d,hd⟩ := (lower_ker Ω _).mp (show expand T ℵ₀ v w ∈ (lower Ω).ker from hw)
    have h := (lower_ker Ω _).mpr (relations_mask Ω hd (↑(S.image v) : Set Labels))
    rw [mask_expand,Finset.coe_image,Set.preimage_image_eq _ hv] at h
    exact h
  let s := (cuts T ℵ₀ (Fin r)).localGenerators K (n+1)
  have hg (z : Local T ℵ₀ r) (hz : z ∈ s) : ∃ p : Piece T n r, p.val = z ∧ p.cost H v ≠ none := by
    obtain ⟨S,hp,hs,hz,hb⟩ := hz
    let p : Piece T n r := ⟨z,S,hp,hs,hb⟩
    obtain ⟨d,hd⟩ := (lower_ker Ω _).mp (show expand T ℵ₀ v z ∈ (lower Ω).ker from hz)
    have he := (p.cost_iff H hv d⁻¹).mpr ((equal_donor Ω).mpr (by rwa [inv_inv]))
    exact ⟨p,rfl,by rw [he]; simp⟩
  have mul (z w : Local T ℵ₀ r) (hz : z ∈ s)
      (h : ∃ L : List (Piece T n r), pieces L = w ∧ goodList H v L) :
      ∃ L : List (Piece T n r), pieces L = z*w ∧ goodList H v L := by
    obtain ⟨p,rfl,hp⟩ := hg z hz
    obtain ⟨L,rfl,hL⟩ := h
    refine ⟨p::L,rfl,?_⟩
    intro q hq
    exact (List.mem_cons.mp hq).elim (fun he => he.symm ▸ hp) (hL q)
  have hinv (z : Local T ℵ₀ r) (hz : z ∈ s) : z⁻¹ ∈ s := by
    obtain ⟨S,hp,hs,hz,hb⟩ := hz
    exact ⟨S,hp,hs,K.inv_mem hz,Subgroup.inv_mem _ hb⟩
  exact Subgroup.closure_induction_left
    (p:=fun w _ => ∃ L : List (Piece T n r), pieces L = w ∧ goodList H v L)
    ⟨[],rfl,by simp [goodList]⟩ (fun z hz w _ => mul z w hz)
    (fun z hz w _ => mul z⁻¹ w (hinv z hz)) (local_generation T ℵ₀ hc K hk hx)

theorem list_test (hc : centralLayer (Local.{0} T ℵ₀ r) (n+1) = ⊥)
    {v : Fin r → Labels} (hv : Function.Injective v)
    (w : Local T ℵ₀ r) (d : D) :
    letters (readers T ℵ₀ H) (expand T ℵ₀ v w) = donor (readers T ℵ₀ H) d ↔
      ∃ L : List (Piece T n r), pieces L = w ∧ goodList H v L ∧ total H v L = d := by
  constructor
  · intro h
    obtain ⟨L,rfl,hL⟩ := list_for_kernel H hc hv
      (x:=w) ((lower_ker _ _).mpr ⟨_,(equal_donor _).mp h⟩)
    exact ⟨L,rfl,hL,donor_faithful _ ((valid_list H hv L hL).symm.trans h)⟩
  · rintro ⟨L,rfl,hL,rfl⟩
    exact valid_list H hv L hL

#print axioms list_test
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

