import IU11121RowsEndpoints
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


theorem round_bits (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (base : SameBase V e ρ ν) (ro : RayRoster V i (V.app μ i) p d e ρ ν f g) :
    ∃ s, V.mem s d ∧ V.app ρ s = V.empty ∧ ∀ z, V.mem z p → ¬ V.mem z s →
      ∀ q, V.mem q (V.app μ i) → RoundBits V (V.app μ i) f z q := by
  have ho := law.1.2.1.2.2.2.2.1
  have rad := interval_full law.1.1 law.1.2.1
  let o := V.app μ i
  obtain ⟨r,hr⟩ := V.relate o d (push ρ (push V.empty (push p (push o (V.env f)))))
    (fun v => V.atPair (v 2) (v 1) (v 3) ∧ ∀ z, V.mem z (v 4) → ¬ V.mem z (v 1) →
      RoundBits V (v 5) (v 6) z (v 0)) (by
      unfold RoundBits
      repeat' first | apply dLt | apply D.iff | apply D.some | apply D.both | apply D.atPair |
        apply D.neg | apply D.atom | apply D.every | apply D.imp)
  have cr := (probability_charge law.2.2.1).1
  obtain ⟨h,mh,rh⟩ := select hr (by
    intro q mq
    obtain ⟨J,hJ⟩ := V.cut o (V.env q) (fun s => RatLT V.toSets (s 1) (s 0)) (dLt V 1 0)
    change ∀ r, V.mem r J ↔ V.mem r o ∧ RatLT V.toSets q r at hJ
    have sub : V.sub J o := fun _ m => ((hJ _).mp m).1
    obtain ⟨s,ms,zs,eq⟩ := tails_transfer law pr be se ed base ho ro sub
      (ro.1.2 _ mq).1 (ro.2.1.2 _ mq).1 (ro.2.2 _ mq).1 (ro.2.2 _ mq).2.1 (by
        intro z mz
        obtain ⟨x,y,mx,my,rfl⟩ := (law.2.1.1 _).mp mz
        obtain ⟨cy,_,yo,_⟩ := (rad _).mp my
        constructor
        · intro no
          have qy : V.mem q y := Classical.byContradiction fun n =>
            no ((ray_member ro law.2.1.1 mq x y).mpr ⟨mx,my,n⟩)
          obtain ⟨r',m,lt⟩ := (cy.2.1 _ qy).2
          exact ⟨_,(hJ _).mpr ⟨yo _ m,lt⟩,fun k =>
            ((ray_member ro law.2.1.1 (yo _ m) x y).mp k).2.2 m⟩
        rintro ⟨r',mj,no⟩ k
        apply no
        refine (ray_member ro law.2.1.1 (sub _ mj) x y).mpr ⟨mx,my,?_⟩
        exact fun m => ((ray_member ro law.2.1.1 mq x y).mp k).2.2
          (cy.2.2 _ _ ((ho _).mp mq).1 m ((hJ _).mp mj).2))
    have zero := (cr.2 _ ms).2
    rw [zs] at zero
    refine ⟨_,ms,zero,?_⟩
    intro z mz no
    apply (round_read ro.1 mq).mpr
    rw [eq _ mz no]
    exact exists_congr fun u => by rw [hJ,and_assoc])
  obtain ⟨s,ms,un,zs⟩ := null_cup law.2.2.1 (unit_countable ho) mh
    (fun _ m => map_at cr (rh _ m).1)
  exact ⟨_,ms,zs,fun _ m n _ k => (rh _ k).2 _ m fun h' => n ((un _).mpr ⟨_,k,h'⟩)⟩

def LegalValue (V : ZFCModel.{0}) (o f z y : V.obj) :=
  ∀ q, V.mem q y ↔ V.mem q o ∧ ¬ ∃ s, V.atPair f q s ∧ V.mem z s

theorem legal_read (mf : V.Map f o d) :
    LegalValue V o f z y ↔ ∀ q, V.mem q y ↔ V.mem q o ∧ ¬ V.mem z (V.app f q) := by
  apply forall_congr'
  intro q
  refine iff_congr Iff.rfl (and_congr_right fun mq => not_congr ?_)
  exact ⟨fun ⟨_,k,m⟩ => by rw [map_at mf k];exact m,fun m => ⟨_,(mf.2 _ mq).2,m⟩⟩

end
end IU11121.Spectra.FreshRows
