import IU11121RowsTruncation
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

theorem simultaneous_failure (std : StandardApp V) (fa : FiniteSet V A)
    (fail : ∀ s, V.mem s A → ¬Sustains V κ N p T s n d) :
    ∃ j : Iℕ V, ∀ s, V.mem s A → ¬Attains V κ N p T s n d j.val := by
  obtain ⟨R,rr⟩ := V.relate A V.omega (push N (push p (push T (push n (V.env d)))))
    (fun z => ¬Attains V κ (z 2) (z 3) (z 4) (z 0) (z 5) (z 6) (z 1))
    (D.neg (dAttains std κ 5 6 7 0 8 9 1))
  obtain ⟨f,mf,read⟩ := select rr (by
    intro s ms
    by_contra h
    apply fail _ ms
    intro l ml
    by_contra e
    exact h ⟨l,ml,e⟩)
  obtain ⟨j,bj⟩ := numeric_image_bound fa mf
  refine ⟨j,?_⟩
  intro s ms h
  exact read _ ms (attain_mono h ((ord_mem V.omega_ord j.num).1 _ (bj _ ms)))

theorem failure_ceiling (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (fail : ∀ s, V.mem s T → ¬Sustains V κ N p T s α.val β.val) (L : Iℕ V) :
    ∃ j : Iℕ V, L ≤ j ∧
      ∀ f b, Truncation V κ N p T f b j.val → ∀ s k, V.mem s T →
        Node V.toSets κ N s k → V.mem k L.val →
          β * number V (V.app f s) < α * number V b := by
  obtain ⟨A,fa,rd⟩ := finite_truncation std sc κ T L
  obtain ⟨i,hi⟩ := simultaneous_failure std fa (fun _ l => fail _ ((rd _).mp l).1)
  refine ⟨i+L,le_add_of_nonneg_left (ProductSpace.N.nonneg _),?_⟩
  intro f b tr s k ms nd mk
  by_contra! h
  have no := hi s ((rd _).mpr ⟨ms,k,nd,mk⟩)
  apply no
  exact attain_mono ((attain_read ms).mpr ⟨f,b,tr,h⟩)
    (ProductSpace.N.sub.mp (le_add_of_nonneg_right (ProductSpace.N.nonneg L)))

theorem positive_mass (mr : V.mem r T) (pos : InternalTree.Positive V.toSets κ N p T r)
    (d : Iℕ V) : ∃ m : Iℕ V, 0 < m ∧ Sustains V κ N p T r d.val (d*m).val := by
  obtain ⟨a,ma,ne,work⟩ := pos
  let m : Iℕ V := ⟨a,ma⟩
  refine ⟨m,ProductSpace.N.pos.mpr ne,?_⟩
  intro l ml
  obtain ⟨f,b,y,mf,mb,nb,mul,gt,bd,loc⟩ := work l ml
  have eq : y = (m * number V (V.app f r)).val := by
    rw [← num_recover (mf.2 _ mr).1] at mul
    exact mul_iff.mp mul
  have le : number V b ≤ m * number V (V.app f r) := by
    rw [ProductSpace.N.sub,num_recover mb,← eq]
    exact gt
  apply (attain_read mr).mpr
  refine ⟨f,b,⟨mf,mb,nb,bd,loc⟩,?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left le (ProductSpace.N.nonneg _)

end
end IU11121.Spectra.FreshRows
