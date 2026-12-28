import IU4101InternalBorelProduct
import IU4102RawCoordinateTests
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def MaskFor (w g S m : V) : Prop :=
  ∀ n : V, n ∈ m ↔ n ∈ w ∧ ∃ x : V, val g n x ∧ x ∈ S

def maskForF (w g S m : Nat) : IU4102.F :=
  .all (iffF (.mem 0 (m+1)) (both (.mem 0 (w+1))
    (ex (both (valF (g+2) 1 0) (.mem 0 (S+2))))))

theorem maskForS (env : Nat → V) (w g S m : Nat) :
    sat (maskForF w g S m) env ↔ MaskFor (env w) (env g) (env S) (env m) := by
  simp only [maskForF,MaskFor,iffS,andS,exS,valS,sat,push]

theorem mask_exists (H : ZF V) (w g S : V) :
    ∃ m : V, MaskFor w g S m := by
  exact sep H w (fun n => ∃ x, val g n x ∧ x ∈ S)
    (ex (both (valF 2 1 0) (.mem 0 3))) (push g fun _ => S)
    (by intros; simp only [exS,andS,valS,sat,push])

theorem mask_exact {w A g S m : V} (map : maps g w A)
    (onto : ∀ a : V, a ∈ A → ∃ n : V, val g n a)
    (subS' : sub S A) (mask : MaskFor w g S m) (x : V) :
    x ∈ S ↔ ∃ n : V, n ∈ m ∧ val g n x := by
  constructor
  · intro h
    obtain ⟨n,v⟩ := onto x (subS' x h)
    exact ⟨n,(mask n).mpr ⟨(typed map v).1,x,v,h⟩,v⟩
  · rintro ⟨n,hm,hx⟩
    obtain ⟨_,y,hy,ys⟩ := (mask n).mp hm
    exact unique map hy hx ▸ ys

theorem mask_roster (H : ZF V) {w K g f : V} (fmap : maps f w K) :
    ∃ R : V, graph R (el w) (fun m => sub m w) ∧
      ∀ i m : V, val R i m ↔ i ∈ w ∧ ∃ S : V, val f i S ∧ MaskFor w g S m := by
  exact makeGraph H ⟨w,fun _ => Iff.rfl⟩
    (fun i m => ∃ S, val f i S ∧ MaskFor w g S m)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (maskForF 5 6 0 1)))))
    (push f (push w fun _ => g))
    (by intros; simp only [exS,andS,pairS,valS,maskForS,push])
    (fun _ _ _ ⟨_,_,h⟩ n hn => ((h n).mp hn).1)
    (by
      intro i iw
      obtain ⟨S,v⟩ := total fmap iw
      obtain ⟨m,mask⟩ := mask_exists H w g S
      refine ⟨m,fun z => ⟨?_,fun e => ⟨S,v,e.symm ▸ mask⟩⟩⟩
      rintro ⟨S',v',other⟩
      have eq := unique fmap v' v
      subst S'
      exact ext H fun n => (other n).trans (mask n).symm)


theorem mask_roster_recovers (H : ZF V) {w A K g f : V}
    (fmap : maps f w K) (fonto : ∀ S : V, S ∈ K → ∃ n : V, val f n S)
    (gmap : maps g w A) (gonto : ∀ x : V, x ∈ A → ∃ n : V, val g n x)
    (members : ∀ S : V, S ∈ K → sub S A) :
    ∃ R : V, graph R (el w) (fun m => sub m w) ∧
      (∀ S : V, S ∈ K ↔ ∃ i m, val R i m ∧ ∀ x : V,
        x ∈ S ↔ ∃ n : V, n ∈ m ∧ val g n x) ∧
      (∀ i m S : V, val R i m → val f i S → MaskFor w g S m) := by
  obtain ⟨R,gR,read⟩ := mask_roster H fmap
  have exactly (i m S : V) (ri : val R i m) (fs : val f i S) : MaskFor w g S m := by
    obtain ⟨_,S',v,h⟩ := (read i m).mp ri
    exact unique fmap v fs ▸ h
  refine ⟨R,gR,fun S => ?_,exactly⟩
  constructor
  · intro sk
    obtain ⟨i,fi⟩ := fonto S sk
    obtain ⟨m,rm⟩ := total gR (typed fmap fi).1
    exact ⟨i,m,rm,mask_exact gmap gonto (members S sk) (exactly i m S rm fi)⟩
  · rintro ⟨i,m,ri,fit⟩
    obtain ⟨_,S',fi,hm⟩ := (read i m).mp ri
    have sk := (typed fmap fi).2
    have eq : S = S' := ext H (fun x =>
      (fit x).trans (mask_exact gmap gonto (members S' sk) hm x).symm)
    exact eq.symm ▸ sk

theorem mask_roster_original_bit {w a D i j g R k m n bit S A : V}
    (raw : IU4102.Native.RawAddressData w a D) (row' : val D i R) (successor : succ j i)
    (slot : val R k m) (gmap : maps g w A)
    (rowMask : MaskFor w g S m) (nv : val g n bit) :
    IU4102.Native.RawTest D i k n bit ↔ bit ∈ S := by
  refine (IU4102.Native.rawTestBit raw row' slot successor).trans ⟨?_,?_⟩
  · intro nm
    obtain ⟨_,t,nt,ts⟩ := (rowMask n).mp nm
    exact unique gmap nt nv ▸ ts
  · intro bs
    exact (rowMask n).mpr ⟨(typed gmap nv).1,bit,nv,bs⟩

end IU4101InternalCollapse
