import IU4102TypedReprefix
import IU4102EqualAtLimit
import IU4102JointJointProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₂ D P u v r x s A Y Z d T : V}

def PrefixCoupling (w u v p k V₀ V₁ D₀ D₂ P : V) : Prop :=
  ∀ r, r ∈ P ↔ maps r w w ∧ ∃ x s A Y Z,
    val u r x ∧ val v r s ∧ val p x A ∧ val V₀ s Y ∧ val V₁ s Z ∧
      RawBelow A Y k ∧ SameSplit k D₀ Y ∧ SameSplit k D₂ Z

def sameSplitF (k D Y : Nat) : F :=
  .all (iffF (valF (D+1) (k+1) 0) (valF (Y+1) (k+1) 0))

theorem sameSplitS (s : Nat → V) (k D Y : Nat) :
    sat (sameSplitF k D Y) s ↔ SameSplit (s k) (s D) (s Y) := by
  simp only [sameSplitF,SameSplit,sat,iffS,valS,push]

theorem prefixCoupling (H : ZF V) (w u v p k V₀ V₁ D₀ D₂ : V) :
    ∃ P, PrefixCoupling w u v p k V₀ V₁ D₀ D₂ P := by
  obtain ⟨S,m⟩ := graphSpace H w w
  obtain ⟨P,r⟩ := sep H S (fun r => ∃ x s A Y Z,
    val u r x ∧ val v r s ∧ val p x A ∧ val V₀ s Y ∧ val V₁ s Z ∧
      RawBelow A Y k ∧ SameSplit k D₀ Y ∧ SameSplit k D₂ Z)
    (ex (ex (ex (ex (ex (both (valF 6 5 4) (both (valF 7 5 3) (both (valF 8 4 2)
      (both (valF 10 3 1) (both (valF 11 3 0) (both (rawBelowF 2 1 9)
        (both (sameSplitF 9 12 1) (sameSplitF 9 13 0)))))))))))))
    (push u (push v (push p (push k (push V₀ (push V₁ (push D₀ fun _ => D₂)))))))
    (by intro; simp only [exS,andS,valS,rawBelowS,sameSplitS,push])
  exact ⟨P,fun x => (r x).trans (and_congr (m x) Iff.rfl)⟩

theorem PrefixCoupling.read (prod : StreamProduct w u v)
    (chart : PhysicalChart w a I z o N X p) (raw : RawChart w X V₀ V₁)
    (pc : PrefixCoupling w u v p k V₀ V₁ D₀ D₂ P)
    (rp : r ∈ P) (rx : val u r x) (rs : val v r s) (xa : val p x A)
    (sy : val V₀ s Y) (sz : val V₁ s Z) :
    RawBelow A Y k ∧ SameSplit k D₀ Y ∧ SameSplit k D₂ Z := by
  obtain ⟨_,_,_,_,_,_,rx',rs',xa',sy',sz',ans⟩ := (pc _).mp rp
  cases unique prod.fst rx' rx
  cases unique prod.snd rs' rs
  cases unique chart.fn xa' xa
  cases unique raw.1 sy' sy
  cases unique raw.2 sz' sz
  exact ans

theorem PhysicalChart.nearHybrid (H : ZF V) (ha : ord a)
    (bank : ColumnBank w a I z o e₂ N) (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ax : A ∈ X) (tx : T ∈ X) (low : RawBelow A Y k)
    (near : Near w I z o N d Y T) :
    ∃ B, B ∈ X ∧ RawBelow T B k ∧ Near w I z o N d A B := by
  obtain ⟨B,rb,eq⟩ := actualRawPrefixSplice (u := k) H ((chart.space _).mp tx) ((chart.space _).mp ax)
  have head : RawBelow T B k := fun r rk f => (rawSplicePrefix eq _ (ha.1 _ ka _ rk) rk f).symm
  refine ⟨B,(chart.space _).mpr rb,head,?_⟩
  intro q l m n h g qd pos mh mg
  by_cases lk : l ∈ k
  · exact near _ _ _ _ _ _ qd pos ((relReplace (low l lk) m h).mp mh)
      ((relReplace (head l lk) m g).mpr mg)
  cases rb.cellUnique ((relReplace (rawSpliceTail eq l (pos.extent bank).2.1 lk) m h).mpr mh) mg
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

#print axioms prefixCoupling
#print axioms PhysicalChart.nearHybrid
end IU4102.Native
