import FirstJump.AttainmentInternal
import RR.ModelReady

/-! A unique path through a decidable internal binary tree is computable
from that tree. The search and the compactness bound are model-internal. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.AttainmentInternal
noncomputable section
namespace FirstJump.RecoveryInternal
universe u
variable {M : Model.{u}} {T z X : Real M}
open Classical Computes
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

def Determined (T : Real M) (i w : N M) :=
  i < lo w ∧ ∀ j, j < S (lastWord (lo w)) →
    Lives T (lo w) (sample j) → bit (sample j) i = hi w

theorem determinedPC (t : TLe T X) :
    Check (bit X) (fun j => Determined T (lo j) (hi j)) := by
  apply Check.both (Check.lt ident.left ident.right.left)
  apply checkEvery _ (lastWordPC ident.right.left).succ
  have h := (livesPC t ident.left.right.left ident.right).both
    (Check.eq (samplePC ident.right ident.left.left) ident.left.right.right).neg
  exact h.neg.congr fun _ => ⟨fun a b => not_not.mp fun c => a ⟨b,c⟩,
    fun a h => h.2 (a h.1)⟩

theorem determine (p : TreeOf (fun r => r = z) T) (i : N M) :
    ∃ w, Determined T i w := by
  let P := fun n r => stage (Exit.treeOpen T) 0 n r ∨ (i < n ∧ bit r i = bit z i)
  have d : ChoiceDef M P := fun n r => (stageD (RV.const _) (Num.const _) n r).or
    (((Num.const _).lt n).and ((bitD r (Num.const _)).eq (Num.const _)))
  have l (n) : Local n (P n) := by
    rintro r s e (h|⟨hi,h⟩)
    · exact .inl (stageL _ _ _ _ _ e h)
    exact .inr ⟨hi,(e _ hi).symm.trans h⟩
  have u (m n) (b : m ≤ n) (r) : P m r → P n r :=
    Or.imp (stage_mono b r) fun ⟨h,k⟩ => ⟨tll h b,k⟩
  have c (r) : ∃ n, P n r := by
    by_cases h : r = z
    · exact ⟨S i,.inr ⟨next i,by rw [h]⟩⟩
    have o : OpenAt (Exit.treeOpen T) 0 r := by
      apply (Exit.outside _ _).mpr
      apply Classical.byContradiction
      intro no
      refine h ((p r).mpr fun n => ?_)
      have v : bit T (Cyl r n) ≠ 0 := fun e => no ⟨n,e⟩
      unfold bit at v ⊢
      by_cases b : M.mem (Cyl r n).v T.v
      · exact ite_eq_left b
      · exact False.elim (v (ite_eq_right b))
    obtain ⟨n,a⟩ := (covered _ _ _).mp o
    exact ⟨n,.inl a⟩
  obtain ⟨n,g⟩ := bounded_stage d l u c
  have live : Lives T n z := (lives_iff _ _ _).mpr fun k _ v =>
    nz ((((p z).mp rfl) k).symm.trans v)
  refine ⟨cp n (bit z i),?_⟩
  simp only [Determined,lo_cp,hi_cp]
  exact ⟨((g z).resolve_left live).1,fun j _ b => ((g _).resolve_left b).2⟩

theorem compute (t : TLe T X) (p : TreeOf (fun r => r = z) T) : TLe z X := by
  obtain ⟨f,h,v⟩ := choose_check (P:=Determined T) (determinedPC t) (determine p)
  apply h.right.cong
  intro i
  let n := lo (f i)
  have e := agreeCyl (sample_mem (Cyl z n))
  have live : Lives T n z := (lives_iff _ _ _).mpr fun k _ u =>
    nz ((((p z).mp rfl) k).symm.trans u)
  have b := (v i).2 (Cyl z n) (ltS.mpr (level_le _ _ ⟨z,rfl⟩)) (livesL _ _ _ _ e live)
  exact b.symm.trans (e i (v i).1).symm


/-- A trial can eliminate a prefix only when its whole proposed word
already fits. No bound on how late the word will be proposed is imposed. -/
def Eliminates (a : Fn M) (w t : N M) :=
  let v := a (cp 0 t)
  v = cp 1 (hi v) ∧ lo (hi v) ≤ lo w ∧ InCyl (sample w) (hi v)

theorem enum_tree {a : Fn M} {W : Real M} (u : Computes (bit X) a) (e : Enumerates a W) :
    ∃ T, TLe T X ∧ TreeOf (fun r => ¬ OpenAt W 0 r) T := by
  have v := u.ap ((kon 0).pair ident.right)
  have d : Check (bit X) (fun i => Eliminates a (lo i) (hi i)) :=
    (Check.eq v ((kon 1).pair v.right)).both
      ((Check.le v.right.left ident.left.left).both (inCylPC ident.left v.right))
  obtain ⟨T,k,h⟩ := check_real (checkEvery (T:=fun w t => ¬Eliminates a w t)
    d.neg ident.left)
  refine ⟨T,k,fun r => ?_⟩
  constructor
  · intro g n
    rw [bit_one,h]
    rintro t _ ⟨b,l,z⟩
    rw [Cyl,lo_tab] at l
    have p := agreeCyl (sample_mem (Cyl r n))
    exact g ⟨_,(e _ _).mpr ⟨t,b⟩,z.transfer (fun i hi => (p i (tll hi l)).symm)⟩
  rintro g ⟨w,b,z⟩
  obtain ⟨t,p⟩ := (e _ _).mp b
  let n := plus (S t) (lo w)
  have q := (h (Cyl r n)).mp (bit_one.mp (g n))
  have l : t < lo (Cyl r n) := by rw [Cyl,lo_tab]; exact tll (next _) (leP _ _)
  apply q t l
  simp only [Eliminates,p,hi_cp,true_and]
  exact ⟨by rw [Cyl,lo_tab]; exact leQ _ _,z.transfer ((agreeCyl (sample_mem _)).mono (leQ _ _))⟩

theorem compute_open {a : Fn M} {W : Real M}
    (u : Computes (bit X) a) (e : Enumerates a W)
    (p : ∀ r, ¬ OpenAt W 0 r ↔ r = z) : TLe z X := by
  obtain ⟨T,t,h⟩ := enum_tree u e
  exact compute t (fun r => (p r).symm.trans (h r))

/-- Jump reduction at a single pair, with the internal test enumerating
the complement of the singleton at level zero. -/
theorem jump_of_open {x f : Real M} {a : Fn M} {W : Real M}
    (u : Computes (bit (join x f)) a) (e : Enumerates a W)
    (p : ∀ r, ¬ OpenAt W 0 r ↔ r = z)
    (dom : TLe x f) (complete : TLe (jump x) (join x z)) : TLe (jump x) f :=
  complete.trans (join_le dom ((compute_open u e p).trans (join_le dom (TLe.refl f))))

end FirstJump.RecoveryInternal
