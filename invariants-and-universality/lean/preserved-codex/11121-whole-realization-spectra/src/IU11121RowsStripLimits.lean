import IU11121RowsStripOrder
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


def RawStrip (V : ZFCModel.{0}) (e ρ a ν t : V.obj) :=
  ∀ u, V.mem u e → ∃ x y r s, Intersection V.toSets u a x ∧ Intersection V.toSets u t y ∧
    V.atPair ρ x r ∧ V.atPair ν y s ∧ V.sub r s

theorem strip_read (al : FieldE V p d) (cr : ChargeE V d ρ) (cn : ChargeE V d ν)
    (ed : V.sub e d) (ma : V.mem a d) (mt : V.mem t d) :
    RawStrip V e ρ a ν t ↔ StripLE V e ρ a ν t := by
  apply forall_congr'
  intro u
  apply forall_congr'
  intro mu
  have mx := inM al (ed _ mu) ma
  have my := inM al (ed _ mu) mt
  constructor
  · rintro ⟨x,y,r,s,hx,hy,hr,hs,le⟩
    have xx : x = meetE V u a := V.laws.ext _ _ fun z => (hx _).trans (onM _ _ _ z).symm
    have yy : y = meetE V u t := V.laws.ext _ _ fun z => (hy _).trans (onM _ _ _ z).symm
    subst x y
    change V.sub (qty V ρ _).val (qty V ν _).val
    rw [qty_val cr.1 mx,qty_val cn.1 my,map_at cr.1 hr,map_at cn.1 hs]
    exact le
  exact fun le => ⟨_,_,_,_,onM _ _ _,onM _ _ _,qty_at cr.1 mx,qty_at cn.1 my,le⟩

theorem meet_sequence (sig : Sigma V.toSets p d) (mu : V.mem u d)
    (mf : V.Map f V.omega d) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a) :
    ∃ g, V.Map g V.omega d ∧ Inc V.toSets g ∧ UnionSeq V.toSets g (meetE V u a) ∧
      ∀ n, V.mem n V.omega → V.app g n = meetE V u (V.app f n) := by
  obtain ⟨r,hr⟩ := V.relate V.omega d (push u (V.env f))
    (fun s => ∃ x, V.atPair (s 3) (s 0) x ∧ Intersection V.toSets (s 2) x (s 1))
    (by unfold Intersection;sets16410)
  obtain ⟨g,mg,ev⟩ := select hr fun _ m =>
    ⟨_,inM (sigma_field sig) mu (mf.2 _ m).1,_,(mf.2 _ m).2,onM _ _ _⟩
  have eq (n) (mn : V.mem n V.omega) : V.app g n = meetE V u (V.app f n) := by
    obtain ⟨x,k,h⟩ := ev _ mn
    change V.atPair f n x at k
    rw [map_at mf k]
    exact V.laws.ext _ _ fun z => (h _).trans (onM _ _ _ z).symm
  refine ⟨g,mg,?_,?_,eq⟩
  · intro n mn z
    rw [eq _ mn,eq _ (V.laws.infinity.1.2 _ mn),onM,onM]
    exact fun h => ⟨h.1,inc _ mn z h.2⟩
  intro z
  rw [onM,un]
  constructor
  · rintro ⟨zu,n,mn,k⟩
    exact ⟨n,mn,by rw [eq _ mn,onM];exact ⟨zu,k⟩⟩
  rintro ⟨n,mn,k⟩
  rw [eq _ mn,onM] at k
  exact ⟨k.1,n,mn,k.2⟩

theorem strip_inc (pr : Probability V.toSets p d ρ)
    (ed : V.sub e d) (mf : V.Map f V.omega d)
    (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (le : ∀ n, V.mem n V.omega → StripLE V e ρ (V.app f n) ν t) :
    StripLE V e ρ a ν t := by
  intro u mu
  obtain ⟨g,mg,ig,ug,eq⟩ := meet_sequence pr.1 (ed _ mu) mf inc un
  exact bounded_limit pr (probability_charge pr)
    (fun _ _ => le_add_of_nonneg_right (amount_nonneg _)) mg ig ug
    fun n mn => by rw [eq _ mn];exact le _ mn _ mu

end
end IU11121.Spectra.FreshRows
