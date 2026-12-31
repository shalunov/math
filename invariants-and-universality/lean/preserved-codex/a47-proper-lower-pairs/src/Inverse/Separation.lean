import Inverse.Witnesses
import CohenInternal.Pull
import LeastPredecessor.Internal.Bridge
open LeastPredecessor.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

theorem explains (p : Runs (lo i) T V) (q : Runs (lo (hi i)) T W)
    (g : Runs (lo (hi (hi i))) (join (join B V) W) G)
    (r : ¬Joint.JointOpen (join B V) (hi (hi (hi i))) W)
    (n : ¬TLe G (join B V)) : checks B G T i := by
  constructor
  · intro j
    obtain ⟨s,u⟩ := g.prefix j
    obtain ⟨w,b,c,_⟩ := witness_words p q (plus s j) 0
    refine ⟨w,b,ll (leQ _ _) (.inl c.symm),?_⟩
    exact (u.grow (ll (leP _ _) (.inl c.symm))).localize
      (weave (weave (same _ _) (b.1.unique p)) (b.2.unique q))
  intro j
  have z : ¬∀ k, ∃ t, writes j (join B V) t k G :=
    fun h => n ((programs _ _).mpr ⟨j,writes_total h⟩)
  obtain ⟨k,t⟩ := Classical.not_forall.mp z
  refine ⟨k,fun w b => ⟨?_,?_⟩⟩
  · rintro ⟨l,h,a⟩
    exact r (joint_iff.mpr ⟨token w,
      (Joint.accept_local (weave (same _ _) ((b.1.unique p).mono l)) _).mpr h,
      a.transfer (flip ((b.2.unique q).mono l))⟩)
  intro e
  exact t ⟨_,e.localize (flip (weave (same _ _) (b.1.unique p)))⟩

theorem bad_iff : bad B G T ↔ ∃ i, checks B G T i := by
  refine ⟨?_,fun ⟨_,h⟩ => h.bad⟩
  rintro ⟨V,W,u,v,m,h,n⟩
  obtain ⟨e,p⟩ := program_of_le u
  obtain ⟨d,q⟩ := program_of_le v
  obtain ⟨g,f⟩ := program_of_le h
  obtain ⟨_,_,_,_,_,a,_⟩ := Joint.universal (join B V)
  obtain ⟨k,r⟩ := Classical.not_forall.mp ((a _).mp m)
  refine ⟨cp e (cp d (cp g k)),explains (V:=V) (W:=W) ?_ ?_ ?_ ?_ n⟩
  · simpa only [lo_cp] using p
  · simpa only [hi_cp,lo_cp] using q
  · simpa only [hi_cp,lo_cp] using f
  · simpa only [hi_cp] using r

theorem bad_sigmaFour (p : TLe B Y) (q : TLe G Y) :
    sigmaFour Y (fun z => bad B G (join Y z)) := by
  obtain ⟨D₀,h,a,b,c⟩ := checks_sigmaFour p q
  exact ⟨D₀,h,a,b,fun z => bad_iff.trans (c z)⟩

theorem bad.up (p : bad B G T) (a : TLe T U) : bad B G U := by
  obtain ⟨v,w,l,r,q⟩ := p
  exact ⟨v,w,l.trans a,r.trans a,q⟩

def badDegree (B G : Real M) (h : M.obj) :=
  ∃ T, degree T = h ∧ bad B G T

theorem badDegree_iff : badDegree B G (degree T) ↔ bad B G T :=
  ⟨fun ⟨_,e,h⟩ => h.up ((degree_eq _ _).mp e).1,fun h => ⟨T,rfl,h⟩⟩

theorem badDegree_sigmaFour (p : TLe B Y) (q : TLe G Y) :
    sigmaFour Y (fun z => badDegree B G (degree (join Y z))) := by
  obtain ⟨D₀,h,a,b,c⟩ := bad_sigmaFour p q
  exact ⟨D₀,h,a,b,fun z => badDegree_iff.trans (c z)⟩

end Inverse
