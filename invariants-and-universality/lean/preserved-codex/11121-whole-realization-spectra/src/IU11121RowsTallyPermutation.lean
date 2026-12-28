import IU11121RowsChildTotals
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def FlipPair (V : ZFCModel.{0}) (I d : V.obj) :=
  V.Map d I I ∧ ∀ i, V.mem i I → V.app d (V.app d i) = i

theorem tally_flip (a : Tally V I a₀ α) (flip : FlipPair V I d) :
    Tally V I (fun i => a₀ (V.app d i)) α := by
  obtain ⟨X,f,fx,mf,e,ev⟩ := a
  obtain ⟨R,rr⟩ := V.relate X I (push f (V.env d))
    (fun z => ∃ i, V.atPair (z 2) (z 0) i ∧ V.atPair (z 3) i (z 1)) (by sets16410)
  obtain ⟨g,mg,read⟩ := select rr (by
    intro x mx
    exact ⟨_,(flip.1.2 _ (mf.2 _ mx).1).1,_,(mf.2 _ mx).2,(flip.1.2 _ (mf.2 _ mx).1).2⟩)
  have eq (x) (mx : V.mem x X) : V.app g x = V.app d (V.app f x) := by
    obtain ⟨i,fi,di⟩ := read _ mx
    rw [map_at mf (show V.atPair f x i from fi)]
    exact (map_at flip.1 di).symm
  refine ⟨X,g,fx,mg,e,?_⟩
  intro i S mi hs
  refine ev _ _ (flip.1.2 _ mi).1 ?_
  intro x
  rw [hs]
  constructor
  · intro h
    have mx := (pair_domain mg h).1
    have k := (mf.2 _ mx).2
    have v := (eq _ mx).symm.trans (map_at mg h)
    have t := (flip.2 _ (mf.2 _ mx).1).symm.trans (congrArg (V.app d) v)
    rw [t] at k
    exact k
  intro h
  have mx := (pair_domain mf h).1
  have k := (mg.2 _ mx).2
  rw [eq _ mx,map_at mf h,flip.2 _ mi] at k
  exact k

theorem tally_exception (fb : FiniteSet V B) (sub : V.sub B I) (w : Iℕ V) :
    ∃ c : V.obj → Iℕ V, Tally V I c (number V B * w) ∧
      (∀ i, V.mem i B → c i = w) ∧ (∀ i, ¬ V.mem i B → c i = 0) := by
  classical
  obtain ⟨R,rr⟩ := V.relate B I (V.env I) (fun z => z 1 = z 0) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (fun _ mx => ⟨_,sub _ mx,rfl⟩)
  let t (i) : Iℕ V := if V.mem i B then 1 else 0
  have tb : Tally V I t (number V B) := by
    refine ⟨B,f,fb,mf,rfl,?_⟩
    intro i S _ hs
    have part (x) : V.mem x S ↔ V.mem x B ∧ x = i := by
      rw [hs]
      constructor
      · intro m
        have mx := (pair_domain mf m).1
        exact ⟨mx,(show V.app f x = x from ev _ mx).symm.trans (map_at mf m)⟩
      rintro ⟨mx,rfl⟩
      have h := (mf.2 _ mx).2
      rw [show V.app f x = x from ev _ mx] at h
      exact h
    by_cases mi : V.mem i B
    · have e : S = V.singleton i := V.laws.ext _ _ fun x => by
        rw [part,singleton_iff V.laws]
        exact ⟨And.right,fun eq => ⟨eq.symm ▸ mi,eq⟩⟩
      rw [e,singleton_count]
      simp only [t,mi,ite_true]
    have e := empty_bound (V:=V) (a:=S) (fun x mx => by
      obtain ⟨m,rfl⟩ := (part x).mp mx
      exact (mi m).elim)
    rw [e,number_zero]
    simp only [t,mi,ite_false]
  exact ⟨_,tally_scale tb w,fun _ h => by simp only [t,h,ite_true,one_mul],
    fun _ h => by simp only [t,h,ite_false,zero_mul]⟩

end
end IU11121.Spectra.FreshRows
