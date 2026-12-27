import IU11121RowsAgreement
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

def RecordsFixed {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (R' : RandomOver V W' l)
    (f : V.obj) (G A B C : W'.obj) (x y v T : W.obj) :=
  ∀ n d, V.mem n V.omega → V.mem d V.omega →
    (W.atPair T (R.old n) (R.old d) ↔ FixedAt R R' f G A B C x y v n d)

theorem fixed_table (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (mf : V.Map f V.omega Q)
    (G A B C : W'.obj) (x y v : W.obj) :
    ∃ T, RecordsFixed R R' f G A B C x y v T := by
  obtain ⟨L,list,sm⟩ := lists V
  obtain ⟨P,pos⟩ := carry sp cs sq list sm f G A B C W'.empty
  obtain ⟨D₀,neg⟩ := carry sp cs sq list sm f G A B C W'.one
  obtain ⟨T,hT⟩ := W.relate W.omega W.omega
    (push (R.old L) (push (R.old f) (push x (push y (push v (push P (W.env D₀)))))))
    (fun z => Test W (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0) (z 1))
    (by unfold Test Probe; (repeat' first | apply D.some | apply D.both | apply D.every | apply D.iff | apply D.neg | apply D.imp | apply D.atom | apply liftatPair | apply tOrdered | apply tIndex))
  refine ⟨T,?_⟩
  intro n d mn md
  rw [rel_all hT,and_iff_right ((old_nat R _).mpr mn),and_iff_right ((old_nat R _).mpr md)]
  exact test_iff list mf pos neg mn md

theorem sub_old (R : RandomOver V W k) (h : W.sub (R.old a) (R.old b)) : V.sub a b :=
  fun _ m => (lift_mem R _ _).mp (h _ ((lift_mem R _ _).mpr m))

theorem fixed_increases {T : W.obj} (recF : RecordsFixed R R' f G₂ A₂ B₂ C₂ x₁ y₁ v₁ T) :
    MonotoneTest W T := by
  intro n d e sn sd se de read
  obtain ⟨n,mn,rfl⟩ := nat_old R sn
  obtain ⟨d,md,rfl⟩ := nat_old R sd
  obtain ⟨e,me,rfl⟩ := nat_old R se
  have sub := sub_old R de
  refine (recF _ _ mn me).mpr ?_
  intro x y v xy tv nx ny
  exact (recF _ _ mn md).mp read _ _ _ xy tv
    (fun _ m => nx _ (sub _ m)) (fun _ m => ny _ (sub _ m))

theorem stable_from_children
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (tv : Truth W A₁ B₁ C₁ x₁ y₁ v₁)
    (bd : Bounded W' G₂ (R'.old f) A₂ B₂ C₂)
    (mn : V.mem n V.omega)
    (child : ∀ b, V.mem b V.omega → ∃ d, V.mem d V.omega ∧ V.sub b d ∧
       ∀ j, V.mem j b → W.atPair C₁ (R.old n) (R.old j) →
         FixedAt R R' f G₂ A₂ B₂ C₂ x₁ y₁ v₁ j d) :
    ∃ d, V.mem d V.omega ∧ FixedAt R R' f G₂ A₂ B₂ C₂ x₁ y₁ v₁ n d := by
  have m := (old_nat R _).mpr mn
  have m' := (old_nat R' _).mpr mn
  by_cases bit : W.mem (R.old n) v₁
  · obtain ⟨b,sb,choose⟩ := bd _ m'
    obtain ⟨b,mb,rfl⟩ := nat_old R' sb
    obtain ⟨d,md,sub,read⟩ := child b mb
    refine ⟨d,md,?_⟩
    intro x y v xy truth nx ny
    refine iff_of_true bit ?_
    by_contra h
    obtain ⟨j,sj,wit⟩ := choose x y v xy truth h
    obtain ⟨j,mj,rfl⟩ := (R'.membership _ _).mp sj
    have w := (witness_match mf eq md nx ny (sub _ mj)
      (fun edge => read _ mj edge _ _ _ xy truth nx ny)).mpr wit
    apply (tv.2 _ m).mp bit
    rcases w with ⟨q,_,u|u⟩|u
    · exact .inl ⟨q,u⟩
    · exact .inr (.inl ⟨q,u⟩)
    exact .inr (.inr ⟨_,u⟩)
  have map := (lift_map R mf).1
  have cu := lift_set_product R cube
  rw [lift_omega] at map cu
  obtain ⟨j,hj,wit⟩ := (failure map (onto_lift R mf onto) cu eq.1.1 eq.2.1.1 tv m).mp bit
  obtain ⟨j,mj,rfl⟩ := nat_old R hj
  obtain ⟨d,md,sub,read⟩ := child _ (V.laws.infinity.1.2 _ mj)
  have sj : V.mem j (V.succ j) := (V.mem_succ _ _).mpr (.inr rfl)
  refine ⟨d,md,?_⟩
  intro x y v xy truth nx ny
  have w := (witness_match mf eq md nx ny (sub _ sj)
    (fun edge => read _ sj edge _ _ _ xy truth nx ny)).mp wit
  refine iff_of_false bit (fun h => (truth.2 _ m').mp h ?_)
  rcases w with ⟨q,_,u|u⟩|u
  · exact .inl ⟨q,u⟩
  · exact .inr (.inl ⟨q,u⟩)
  exact .inr (.inr ⟨_,u⟩)

end
end IU11121.Spectra.FreshRows
