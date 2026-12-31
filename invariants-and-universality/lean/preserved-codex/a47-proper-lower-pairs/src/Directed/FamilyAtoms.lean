import Directed.FiniteFamily
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}

def Recurrent (J : Real M → M.obj) (B : Real M) (d : M.obj) :=
  AE (fun X => M.mem d (J (join B X)))

theorem recurrentD (g : Field J) (h : RV A x) (l : IU823FO.V A v) :
    D A (fun w => Recurrent J (x w) (v w)) := by
  apply aeD
  exact l.up.up.up.mem (g.graph (h.up.up.up.join (RV.view (V.last _))))

theorem recurrent_iff (ad : AD M) (g : Family J) :
    Recurrent J B D₀ ↔ Positive (fun X => M.mem D₀ (J (join B X))) := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro h
    have l : AE (fun X => ¬ M.mem D₀ (J (join B X))) :=
      fun k => (not_not.mp fun r => h ⟨k,r⟩ : Thin _ k).sub fun _ m => not_not.mp m
    obtain ⟨_,e,v⟩ := (l.both p).exists_mem
    exact e v
  intro p
  obtain ⟨E,r⟩ := saturate ad
    (fun x => (V.const D₀).mem (g.1.graph ((RV.const B).join x))) p
  apply (random_ae E).mono
  intro X v
  obtain ⟨Y,a,l⟩ := r X v
  rwa [g.2.2 _ _ (join_congr B a)]

theorem ae_reverse (ad : AD M) {L : Real M → Real M → Prop}
    (d : BiRegion M L) (h : AE (fun x => AE (L x))) :
    AE (fun y => AE (fun x => L x y)) := by
  let P := fun t => L (fstTape t) (sndTape t)
  have p : Region M P := fun x => d (fstD x) (sndD x)
  have q : AE P := fubini_in false ad p (by
    change AE (fun x => AE (fun y => L (fstTape (join x y)) (sndTape (join x y))))
    simpa only [fst_join,snd_join] using h)
  have v := fubini_out true ad p q
  change AE (fun y => AE (fun x => L (fstTape (join x y)) (sndTape (join x y)))) at v
  simpa only [fst_join,snd_join] using v

/-- Simultaneity without any external union over degree objects. -/
theorem all_recurrent (ad : AD M) (g : Family J) (B : Real M) :
    AE (fun y => ∀ d, Recurrent J B d → M.mem d (J (join B y))) := by
  let L := fun d y => Recurrent J B d → M.mem d (J (join B y))
  have a : ∀ {Γ : Type u} {A : Ctx M Γ} {v : Γ → M.obj} {x : Γ → Real M},
      IU823FO.V A v → RV A x → D A (fun w => L (v w) (x w)) :=
    fun d x => (recurrentD g.1 (RV.const B) d).imp (d.mem (g.1.graph ((RV.const B).join x)))
  let T := fun x y => ∀ d, M.mem d (J (join B x)) → L d y
  have p : BiRegion M T := by
    intro Γ A x y u v
    apply D.all
    exact ((V.last A).mem (g.1.graph ((RV.const B).join u.up))).imp (a (V.last A) v.up)
  have q (x) : AE (T x) := by
    obtain ⟨k,W,r⟩ := g.2.1 (join B x)
    apply every_degree ad a r
    intro d _
    by_cases e : Recurrent J B d
    · exact AE.mono e fun _ h _ => h
    exact (random_ae B).mono fun _ _ h => (e h).elim
  apply (ae_reverse ad p ((random_ae B).mono fun x _ => q x)).mono
  intro y h d t
  obtain ⟨x,v,w⟩ := (h.both t).exists_mem
  exact v d w t

theorem atoms (ad : AD M) (g : Family J) (B : Real M) :
    ∃ K : M.obj, (∀ d, M.mem d K ↔ Recurrent J B d) ∧
      AE (fun y => ∀ d, M.mem d K → M.mem d (J (join B y))) ∧
      ∀ d, ¬M.mem d K → AE (fun y => ¬ M.mem d (J (join B y))) := by
  have p := all_recurrent ad g B
  obtain ⟨Y,h⟩ := p.exists_mem
  obtain ⟨K,u⟩ := sep (J (join B Y)) (recurrentD g.1 (RV.const B) (V.root M))
  have a (d) : M.mem d K ↔ Recurrent J B d :=
    (u d).trans ⟨And.right,fun v => ⟨h d v,v⟩⟩
  refine ⟨K,a,p.mono (fun _ l d t => l d ((a d).mp t)),?_⟩
  intro d v k
  have n := mt ((a d).trans (recurrent_iff ad g)).mpr v
  have t : Thin (fun X => M.mem d (J (join B X))) k :=
    not_not.mp fun l => n ⟨k,l⟩
  exact t.sub fun _ b => not_not.mp b

end Labels

end Directed
