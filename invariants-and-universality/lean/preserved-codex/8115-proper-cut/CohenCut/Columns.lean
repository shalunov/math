import CohenCut.Baire
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}
variable {T₀ Q₀ : Real M → Prop} {F : N M → Real M → Prop}
open Consumer

theorem spliceD (x : RV C X) (y : RV C Y) (i : Num C I) :
    RV C (fun z => splice (X z) (Y z) (I z)) := by
  let t := Num.norm (IU823FO.V.last C)
  apply FnV.tape
  exact Num.cond (t.lo.eq i.up) (bitD y.up t.hi) (bitD x.up t)

theorem splice_self (x : Real M) (i : N M) : splice x (column x i) i = x := by
  apply Real.by_bit
  intro k
  rw [splice_bit]
  split
  · rename_i e
    rw [column_bit,← e,full_pair]
  rfl

theorem splice_over (x y z : Real M) (i : N M) :
    splice (splice x y i) z i = splice x z i := by
  apply Real.by_bit
  intro k
  simp only [splice_bit]
  split <;> rfl

theorem splice_agree (a : Agree x y k) (b : Agree r s k) (i : N M) :
    Agree (splice x r i) (splice y s i) k := by
  intro j h
  rw [splice_bit,splice_bit,a j h,b _ (llt (hi_bound _) h)]

theorem agree_col (i k : N M) (h : Agree x y (cp i k)) :
    Agree (column x i) (column y i) k := by
  intro j l
  rw [column_bit,column_bit,h _ (cp_lt (strictR _ l))]

def projectionRow (U : Real M) (i p : N M) (x : Real M) :=
  ∃ z, InCyl z (hi p) ∧ OpenAt U (lo p) (splice x z i)

theorem pr_def (U : Real M) (i : N M) : ChoiceDef M (projectionRow U i) := by
  intro Γ C I X j x
  apply D.exR
  let z := RV.view (IU823FO.V.last C)
  exact (inCylD z j.hi.up).and (openD (RV.const _) j.lo.up (spliceD x.up z (Num.const _)))

theorem pr_open (U : Real M) (i p : N M) : Overt (projectionRow U i p) := by
  rintro x ⟨z,w,r⟩
  obtain ⟨k,b⟩ := openO U _ _ r
  exact ⟨k,fun y h => ⟨z,w,b _ (splice_agree h (same _ _) i)⟩⟩

theorem pr_dense (u : Dense U) (i p w : N M) :
    ∃ x, InCyl x w ∧ projectionRow U i p x := by
  let a := sample w
  let b := sample (hi p)
  let n := plus (lo w) (cp i (lo (hi p)))
  obtain ⟨z,c,h⟩ := u (lo p) (Cyl (splice a b i) n)
  have e := agreeCyl c
  have v := agree_col i (lo (hi p)) (e.mono (leQ _ _))
  rw [splice_same] at v
  refine ⟨splice z (column a i) i,?_,column z i,(sample_mem _).transfer v,?_⟩
  · have g := splice_agree (e.mono (leP _ _)) (same (column a i) _) i
    rw [splice_over,splice_self] at g
    exact (sample_mem _).transfer g
  rw [splice_over,splice_self]
  exact h

theorem dense_sections (u : Dense U) (i : N M) :
    residual (fun x => residual (fun z => AllOpen U (splice x z i))) := by
  obtain ⟨D,h⟩ := open_code (pr_def U i) (pr_open U i)
  refine ⟨D,fun p w => ?_,fun x t => ?_⟩
  · obtain ⟨x,e,z⟩ := pr_dense u i p w
    exact ⟨x,e,(h p _).mpr z⟩
  let F (j : N M) (z : Real M) := OpenAt U j (splice x z i)
  have d : ChoiceDef M F := fun j z =>
    openD (RV.const _) j (spliceD (RV.const _) z (Num.const _))
  have o (j) : Overt (F j) := by
    intro z v
    obtain ⟨k,b⟩ := openO U _ _ v
    exact ⟨k,fun y g => b _ (splice_agree (same _ _) g i)⟩
  obtain ⟨W,e⟩ := open_code d o
  refine ⟨W,fun j w => ?_,fun z v j => (e _ _).mp (v j)⟩
  have q := (h _ _).mp (t (cp j w))
  simp only [projectionRow,lo_cp,hi_cp] at q
  obtain ⟨z,b,l⟩ := q
  exact ⟨z,b,(e _ _).mpr l⟩

/-- Kuratowski–Ulam for the single-column replacement map. -/
theorem residual_columns (ad : AD M) (d : Region M T₀) (i : N M)
    (p : ∀ x, residual (fun z => T₀ (splice x z i))) : residual T₀ := by
  obtain ⟨U,h,t⟩ := continuous_piece ad d
  refine ⟨U,h,fun x u => ?_⟩
  obtain ⟨k,q⟩ := t x u
  obtain ⟨y,b,v⟩ := point_at (dense_sections h i) (Cyl x k)
  obtain ⟨z,c,g,a⟩ := point_at (v.and (p y)) (Cyl (column x i) k)
  have j := splice_agree (agreeCyl b) (agreeCyl c) i
  rw [splice_self] at j
  exact (q _ g j).mp a

end CohenCut
