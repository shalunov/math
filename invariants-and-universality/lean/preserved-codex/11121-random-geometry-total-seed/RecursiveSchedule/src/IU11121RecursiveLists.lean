import IU11121RecursiveFinite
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

theorem lift_adjoin (R : RandomOver V W k) (s x) :
    R.old (V.adjoin s x) = W.adjoin (R.old s) (R.old x) := by
  apply W.laws.ext
  intro z
  rw [R.membership,W.adjoin_iff,R.membership]
  constructor
  · rintro ⟨w,m,rfl⟩
    rcases (V.adjoin_iff _ _ _).mp m with h|rfl
    · exact .inl ⟨_,h,rfl⟩
    exact .inr rfl
  rintro (⟨_,m,rfl⟩|rfl)
  · exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl m),rfl⟩
  exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inr rfl),rfl⟩

theorem lift_sub (R : RandomOver V W k) (h : V.sub s t) : W.sub (R.old s) (R.old t) := by
  intro z m
  obtain ⟨_,v,rfl⟩ := (R.membership _ _).mp m
  exact (lift_mem R _ _).mpr (h _ v)

theorem Lists.empty (list : Lists V L) : V.mem V.empty L :=
  (list _).mpr (finite_zero V _)

theorem Lists.sub (list : Lists V L) (hs : V.mem s L) (h : V.sub t s) : V.mem t L :=
  (list _).mpr ⟨join_sub (V := V) h ((list _).mp hs).1,fin_sub ((list _).mp hs).2 h⟩

theorem Lists.adjoin (list : Lists V L) (hs : V.mem s L) (hn : V.mem n V.omega) :
    V.mem (V.adjoin s n) L := by
  have h := (list _).mp hs
  refine (list _).mpr ⟨fun z m =>
    ((V.adjoin_iff _ _ _).mp m).elim (h.1 z) (fun e => e.symm ▸ hn),?_⟩
  exact fin_cover h.2 (fin_single V n) _ (fun _ m =>
    ((V.adjoin_iff _ _ _).mp m).imp_right (Forcing.singleton_iff V.laws _ _).mpr)

theorem Lists.lift (list : Lists V L) (R : RandomOver V W k) : Lists W (R.old L) := by
  intro s
  constructor
  · intro m
    obtain ⟨e,he,rfl⟩ := (R.membership _ _).mp m
    obtain ⟨sub,n,hn,eq⟩ := (list _).mp he
    exact ⟨by rw [← lift_omega R]; exact lift_sub R sub,_,(old_num R _).mpr hn,old_equinum R eq⟩
  intro fin
  refine finite_induction (R.old L) ?_ ?_ fin
  · rw [← lift_empty R,lift_mem]
    exact list.empty
  intro t i _ hi _ mt
  obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp mt
  obtain ⟨n,hn,rfl⟩ := nat_old R hi
  rw [← lift_adjoin R,lift_mem]
  exact list.adjoin ma hn

end
end IU11121.Spectra.Recursive
