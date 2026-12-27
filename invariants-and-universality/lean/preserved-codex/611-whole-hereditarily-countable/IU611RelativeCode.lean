import IU611CanonicalPacket

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def ZipSet (M : Sets.{u}) (c r a : M.obj) :=
  ∀ v, M.mem v a ↔ ∃ x y, M.mem x c ∧ M.mem y c ∧ Zip M x y v ∧ M.atPair r x y

def RelativeCode (M : Sets.{u}) [ZF M] (w a : M.obj) :=
  ∃ d b l f n, CodeFor M a d b l f n ∧ OD M w w b ∧ OD M w w l ∧ OD M w w f ∧ OD M w w n

theorem zippedOD (hc : Cantor M c) (od : OD M w w r) :
    ∃ a, ZipSet M c r a ∧ OD M w w a ∧ ∀ v, M.mem v a → Baire M v := by
  obtain ⟨b,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨a,ha⟩ := separate b
    (P:=fun v => ∃ x y, M.mem x c ∧ M.mem y c ∧ Zip M x y v ∧ M.atPair r x y)
    (by repeat' first | apply L.D.zip | foStep)
  have h : ZipSet M c r a := fun _ => (ha _).trans (and_iff_right_of_imp
    fun ⟨_,_,_,_,z,_⟩ => (hb _).mpr z.1)
  refine ⟨a,h,?_,fun _ m => (hb _).mp ((ha _).mp m).1⟩
  apply odFromTwo (cantorOD w hc) od (P:=ZipSet M)
  · intro α Δ C R A hc hr ha;unfold ZipSet;repeat' first | apply L.Pure.zip | pureStep
  exact fun _ => ⟨fun v => z.ext _ _ (fun i => (v i).trans (h i).symm),fun e => e.symm ▸ h⟩

theorem zippedPacket (hc : Cantor M c) (h : ZipSet M c r a) (rc : RelativeCode M w a) :
    ∃ u d b l f n, ReadsGraph M c r u d b l f n ∧ OD M w w u := by
  obtain ⟨_,_,_,_,_,k,ob,ol,o,ot⟩ := rc
  obtain ⟨_,ou,p,od⟩ := keptPacket k.1 ob ol o ot
  refine ⟨_,_,_,_,_,_,⟨⟨ou,fun x y hx hy v zv => ?_⟩,p,k.1⟩,od⟩
  rw [k.decoded p.tree zv.1,h]
  constructor
  · rintro ⟨_,_,l,m,g,e⟩
    obtain ⟨rfl,rfl⟩ := zv.inj g ((hc _).mp hx) ((hc _).mp hy) ((hc _).mp l) ((hc _).mp m)
    exact e
  exact fun e => ⟨_,_,hx,hy,zv,e⟩

def CodingFailure (M : Sets.{u}) [ZF M] (c w t : M.obj) :=
  ∃ p r a, M.Map p c t ∧ M.Onto p c t ∧ OD M w w p ∧
    (∀ x, M.mem x c → Select M t x (M.app p x)) ∧
    Kernel M c p r ∧ OD M w w r ∧ ZipSet M c r a ∧ OD M w w a ∧
    (∀ v, M.mem v a → Baire M v) ∧ InfinityBorel M a ∧ ¬ RelativeCode M w a

theorem codingFailure (ad : ADPlus M) (hc : Cantor M c)
    (ot : OD M w w t) (tr : M.isTrans t) (sm : M.AtMost t M.omega)
    (h : Omission M w t) : CodingFailure M c w t := by
  obtain ⟨p,r,x,m,o,op,od,k,g,_,_,_,hx,nx,_⟩ := thinGap ad hc ot tr sm h
  obtain ⟨a,l,y,b⟩ := zippedOD hc od
  refine ⟨p,r,a,m,o,op,k,g,od,l,y,b,ad.borel a b,?_⟩
  intro rc
  obtain ⟨_,_,_,_,_,_,code,u⟩ := zippedPacket hc l rc
  exact nx (packetCoverage ad hc code u sm m o op g ot _ (m.2 _ hx).1)

end IU611.Fusion
