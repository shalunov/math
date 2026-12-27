import IU11121RecursiveLists
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}

def num (R : RandomOver V W k) (a : N V) : N W := ⟨R.old a.val,(old_num R _).mpr a.num⟩

theorem num_onto (R : RandomOver V W k) (b : N W) : ∃ a, num R a = b := by
  obtain ⟨a,h,e⟩ := nat_old R b.num
  exact ⟨⟨a,h⟩,N.ext e⟩

theorem num_lt (R : RandomOver V W k) {a b : N V} : num R a < num R b ↔ a < b :=
  N.lt.trans ((lift_mem R _ _).trans N.lt.symm)

theorem num_le (R : RandomOver V W k) {a b : N V} : num R a ≤ num R b ↔ a ≤ b := by
  rw [← not_lt,← not_lt (a := b),num_lt]

theorem num_pos (R : RandomOver V W k) {a : N V} : 0 < num R a ↔ 0 < a :=
  N.pos.trans ((old_ne R _).trans N.pos.symm)

theorem num_one (R : RandomOver V W k) : num R 1 = 1 := by
  apply N.ext
  change R.old V.one = W.one
  unfold Sets.one
  rw [lift_succ,lift_empty]

theorem num_mul (R : RandomOver V W k) (a b : N V) :
    num R (a*b) = num R a * num R b :=
  N.ext ((mul_iff (A := num R a) (B := num R b)).mp
    (old_mul R ((mul_iff (A := a) (B := b)).mpr rfl)))

theorem num_add (R : RandomOver V W k) (a b : N V) :
    num R (a+b) = num R a + num R b := by
  obtain ⟨ht,x,y,dis,un,ex,ey⟩ := plus_spec a b
  apply N.ext
  refine (add_iff (A := num R a) (B := num R b)).mp ⟨(old_num R _).mpr ht,_,_,?_,?_,
    old_equinum R ex,old_equinum R ey⟩
  · intro z hx hy
    obtain ⟨u,hu,rfl⟩ := (R.membership _ _).mp hx
    exact dis _ hu ((lift_mem R _ _).mp hy)
  intro z
  change W.mem z (R.old (a+b).val) ↔ _
  rw [R.membership,R.membership,R.membership]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ((un _).mp hu).imp (fun m => ⟨u,m,rfl⟩) (fun m => ⟨u,m,rfl⟩)
  rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
  · exact ⟨u,(un _).mpr (.inl hu),rfl⟩
  exact ⟨u,(un _).mpr (.inr hu),rfl⟩

theorem num_two (R : RandomOver V W k) : num R 2 = 2 := by
  rw [← one_add_one_eq_two,num_add,num_one,one_add_one_eq_two]

theorem num_frac (R : RandomOver V W k) (a b : N V) :
    R.old (frac a b) = frac (num R a) (num R b) := lift_ordered R _ _

theorem grid_match (mx : Matches R R' Q x₁ x₂) (m a : V.obj) :
    Grid W x₁ (R.old m) (R.old a) ↔ Grid W' x₂ (R'.old m) (R'.old a) := by
  unfold Grid
  rw [old_num,old_num,← lift_empty R,← lift_empty R',← lift_ordered R,← lift_ordered R',
    ← lift_succ R,← lift_succ R',← lift_ordered R,← lift_ordered R',mx.2.2,mx.2.2]
  exact and_congr Iff.rfl (and_congr (or_congr
    ⟨fun h => congrArg _ (R.inj _ _ h),fun h => congrArg _ (R'.inj _ _ h)⟩ Iff.rfl) Iff.rfl)

theorem index_match (mx : Matches R R' Q x₁ x₂) (cx : Cut W.toSets x₁)
    {m : N V} (hm : 0 < m) :
    ∃ a : N V, idx W x₁ (num R m) = num R a ∧ idx W' x₂ (num R' m) = num R' a := by
  obtain ⟨a,e⟩ := num_onto R (idx W x₁ (num R m))
  refine ⟨a,e.symm,(grid_eq (A := num R' a) (mx.cut cx) ((num_pos R').mpr hm)
    ((grid_match mx m.val a.val).mp ?_)).symm⟩
  change Grid W x₁ (num R m).val (num R a).val
  rw [e]
  exact idx_spec cx ((num_pos R).mpr hm)

end
end IU11121.Spectra.Recursive
