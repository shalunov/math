module
public import Occupancy
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count
open Grid

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {a b : Row n}

/-- Uniform O(t^8) for integral pairs in the translated box at radius t^12.
The proof counts occupied cells and repeated integer differences. -/
theorem integral_pairs (hq : Generic V q) (hc : AddDim V 1) (hf : Free V)
    (hm : Minor a b) : Lattice V a b := by
  obtain ⟨Q,hQ,h0⟩ := relation hq hc a b
  obtain ⟨D,hD⟩ := grid_equation Q hQ
  obtain ⟨A,hA⟩ := fixed_steps hq hc hf hm
  have hs' := Grid.scale_pos
  refine ⟨1+(budget D D:ℝ)*(2*scale+3)+A*25,by
    have : 0 ≤ (budget D D:ℝ)*(2*scale+3) := by positivity
    linarith [show (0:ℝ) ≤ A by positivity],fun t ht u v S hs => ?_⟩
  have ht' : 0 < t := by linarith
  obtain ⟨f,ha,⟨x,y,hxy⟩,he⟩ := hD u v
  have hh := pack (N := ⌈scale*t^8⌉) (L := ⌈t^4⌉) (Int.ceil_pos.mpr (by positivity)) S A
    (fun d hd U hu => hA t u v d hd U (fun z hz =>
      ⟨hs z (hu z hz).1,hs _ (hu z hz).2⟩)) ha hxy (by
        intro z hz
        obtain ⟨h₁,h₂,p,hp,hp₁,hp₂⟩ := hs z hz
        refine ⟨index_bound ht h₁,index_bound ht h₂,he _ _ ?_⟩
        obtain ⟨e,he'⟩ := at_point hq hp
        have hz' := congrArg e h0
        rwa [bi_hom,at_form he',at_form he',sub_zero,sub_zero,hp₁,hp₂,map_zero] at hz')
  have hl : ((interval ⌈t^4⌉).card:ℝ) ≤ 5*t^4 := by
    simpa using (show ((interval ⌈1*t^4⌉).card:ℝ) ≤ 5*t^4 by
      convert size (R := 1) zero_le_one (one_le_pow₀ ht (n := 4)) using 1; ring)
  have hn := size hs'.le (one_le_pow₀ ht (n := 8))
  apply (Nat.cast_le (α := ℝ)).mpr hh |>.trans
  push_cast
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hl) (Nat.cast_nonneg _))) ?_
  linarith [show 0 ≤ t^8 by positivity]

theorem only_periods {E : Set (Point n)} {F : fiberRing q} {r : ExpIndex n} {m : ℕ}
    (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (sub : E ⊆ V)
    (hp : Prime F) (hz : fiberEval q F = 0) (hchar : noCharacter (q := q) F)
    (h : ¬quarterBound (q := q) E F r m) (D : Display (q := q) F) :
    ∃ P, D.live E P ∧ ¬D.Few E P m := by
  obtain ⟨P,hl,hf'|⟨i,j,k,l,_,_,hm,hn⟩⟩ := D.obstruction hq hc hf sub hp hz hchar h
  · exact ⟨P,hl,hf'⟩
  exact (hn (integral_pairs hq hc hf hm)).elim

end EAC.ResultI.Count
end
