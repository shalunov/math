import IU11121RowsRandomSplit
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

theorem ticket_cover {f₀ f₁ : V.obj}
    (mf : V.Map f T V.omega) (m₀ : V.Map f₀ T V.omega) (m₁ : V.Map f₁ T V.omega)
    (x : ChildTickets V κ N T f s k g X) (y : ChildTickets V κ N T f₀ s k g Y)
    (z : ChildTickets V κ N T f₁ s k g Z) (fx : FiniteSet V X) (fy : FiniteSet V Y)
    (fz : FiniteSet V Z)
    (cover : ∀ v, Child V.toSets κ N T s k v →
      number V (V.app f v) ≤ number V (V.app f₀ v) + number V (V.app f₁ v)) :
    number V X ≤ number V Y + number V Z := by
  obtain ⟨A,ma⟩ := V.cut X (V.env Y) (fun u => V.mem (u 0) (u 1)) (by sets16410)
  have ax : V.sub A X := fun _ h => ((ma _).mp h).1
  have ay : V.sub A Y := fun _ h => ((ma _).mp h).2
  obtain ⟨B,mb⟩ := difference V.laws X A
  have bx : V.sub B X := fun _ h => ((mb _).mp h).1
  rw [count_decomposition fx ax mb]
  apply add_le_add (number_mono fy ay)
  apply (number_le (fin_sub fx bx) fz).mp
  obtain ⟨r,hr⟩ := V.relate B Z (push f₀ (V.env V.omega))
    (fun u => ∃ v i j d, u 0 = V.ordered v i ∧ u 1 = V.ordered v j ∧
      V.mem j (u 3) ∧ V.atPair (u 2) v d ∧ NatAdd V.toSets d j i)
    (by repeat' first | apply codeNatAdd | apply D.orderedEq | apply D.atom | apply D.atPair | apply D.both | apply D.some)
  apply disjoint_codes hr
  · intro t mt
    obtain ⟨v,i,ch,gs,mi,rfl⟩ := (x _).mp (bx _ mt)
    let a : Iℕ V := ⟨_,(mf.2 _ ch.1).1⟩
    let l : Iℕ V := ⟨_,(m₀.2 _ ch.1).1⟩
    let q : Iℕ V := ⟨_,(m₁.2 _ ch.1).1⟩
    let n : Iℕ V := ⟨i,V.omega_ord.1 _ a.num _ mi⟩
    have lo : l ≤ n := by
      by_contra! e
      have mem := (y _).mpr ⟨v,i,ch,gs,ProductSpace.N.lt.mp e,rfl⟩
      exact ((mb _).mp mt).2 ((ma _).mpr ⟨bx _ mt,mem⟩)
    obtain ⟨j,eq⟩ := internal_gap lo
    have le : number V a.val ≤ number V l.val + number V q.val := cover _ ch
    rw [number_val,number_val,number_val] at le
    have lt : n < l + q := lt_of_lt_of_le (show n < a from ProductSpace.N.lt.mpr mi) le
    rw [eq] at lt
    have jq : j < q := lt_of_add_lt_add_left lt
    exact ⟨_,(z _).mpr ⟨v,j.val,ch,gs,ProductSpace.N.lt.mp jq,rfl⟩,v,i,j.val,l.val,
      rfl,rfl,j.num,(m₀.2 _ ch.1).2,add_iff.mpr (congrArg Subtype.val eq)⟩
  rintro t u w _ _ _ ⟨v,i,j,d,et,ew,mj,p,h⟩ ⟨v',i',j',d',eu,ew',_,p',h'⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((show w = V.ordered v j from ew).symm.trans ew')
  have e := (map_at m₀ (show V.atPair f₀ v d from p)).symm.trans (map_at m₀ p')
  subst d'
  let a : Iℕ V := ⟨d,(pair_domain m₀ p).2⟩
  let b : Iℕ V := ⟨j,mj⟩
  have eq := ((add_iff (A:=a) (B:=b)).mp h).trans ((add_iff (A:=a) (B:=b)).mp h').symm
  subst i'
  exact (show t = V.ordered v i from et).trans (show u = V.ordered v i from eu).symm

end
end IU11121.Spectra.FreshRows
