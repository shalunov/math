import Support
open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {P Q : Type u} [Preorder P] [Preorder Q]

def Path.up {M : Set P} (a : Path M) : Path P :=
  ⟨fun n => a.val n, fun _ _ h => a.down h⟩

theorem gen_cone (p : P) :
    Tendsto (fun a : Path (Iic p) => a.up) (gen (Iic p)) (gen P) :=
  gen_project Subtype.val (fun _ _ h => h)
    (fun a q h => ⟨⟨q,h.trans a.property⟩,h,rfl⟩) _ (fun _ _ => rfl)

theorem gen_cone_prod (p : P) :
    Tendsto (fun a : Path (Iic p × Q) => a.fst.up.pair a.snd) (gen (Iic p × Q)) (gen (P × Q)) :=
  gen_project (fun a : Iic p × Q => (a.1.val,a.2)) (fun _ _ h => h)
    (fun a q h => ⟨(⟨q.1,h.1.trans a.1.property⟩,q.2),h,rfl⟩) _ (fun _ _ => rfl)

theorem cone_back (p : P) {f : Path (P × Q) → Prop} (hf : Nice f)
    (h : ∀ᶠ a in gen (Iic p × Q), f (a.fst.up.pair a.snd)) :
    ∀ᶠ a in gen (P × Q), a.fst.Thru p → f a := by
  obtain ⟨s,ls,hs⟩ := hf.neg
  filter_upwards [hs] with a ha hp
  by_contra hn
  obtain ⟨n,hns⟩ := ha.mp hn
  obtain ⟨m,hm⟩ := hp
  let r := a.val (max n m)
  have rs : r ∈ s := ls (a.down (le_max_left n m)) hns
  let b : Iic p := ⟨r.1,(a.down (le_max_right n m)).1.trans hm⟩
  obtain ⟨c,⟨k,hk⟩,hc,hc'⟩ := gen_exists (b,r.2)
    (h.and ((gen_cone_prod p).eventually hs))
  exact hc'.mpr ⟨k,ls (show (c.fst.up.pair c.snd).val k ≤ r from hk) rs⟩ hc

theorem Nice.some_below {f : Path P → ℕ → Prop} (hf : ∀ n, Nice (fun a => f a n))
    (h : ∀ᶠ a in gen P, ∃ n, f a n) (p : P) :
    ∃ q ≤ p, ∃ n, ∀ᶠ a in gen P, a.Thru q → f a n := by
  unfold Nice at hf
  choose s ls hs using hf
  obtain ⟨a,⟨i,hi⟩,⟨n,hn⟩,ha⟩ := gen_exists p (h.and (eventually_countable_forall.mpr hs))
  obtain ⟨j,hj⟩ := (ha n).mp hn
  refine ⟨a.val (max i j),(a.down (le_max_left i j)).trans hi,n,?_⟩
  filter_upwards [hs n] with b hb hq
  obtain ⟨k,hk⟩ := hq
  exact hb.mpr ⟨k,ls n (hk.trans (a.down (le_max_right i j))) hj⟩

variable {X : Type x} [MeasurableSpace X] {F : Setoid X}
  (mF : MeasurableSet {p : X × X | F.r p.1 p.2})

theorem Name.cone {t : Path P → X} (ht : Name t) (p : P) :
    Name (fun a : Path (Iic p) => t a.up) := by
  intro U hu
  obtain ⟨S,lS,hS⟩ := ht U hu
  exact ⟨Subtype.val ⁻¹' S,fun _ _ h he => lS h he,(gen_cone p).eventually hS⟩

/- Two copies of the restricted name are compared through one
independent third evaluation, on the right-hand condition. -/
include mF in
theorem local_stable {t s : Path P → X} (ht : Name t) (p r : P)
    (h : ∀ᶠ a in gen (P × P), a.Thru (p,r) → F.r (t a.fst) (s a.snd)) :
    Eqv F (fun a : Path (Iic p) => t a.up) (fun a : Path (Iic p) => t a.up) := by
  have hc := ht.cone p
  have hh : ∀ᶠ a in gen (Iic p × P), a.snd.Thru r → F.r (t a.fst.up) (s a.snd) := by
    filter_upwards [(gen_cone_prod p).eventually h] with a ha hr
    exact ha (Path.Thru.both ⟨0,(a.fst.val 0).property⟩ hr)
  refine Nice.force ((hc.prod hc) _ mF) ?_
  rintro ⟨i,j⟩ g hg
  obtain ⟨a,ha,ga,hr,hs⟩ := gen_exists ((i,j),r)
    ((gen_fst.eventually hg).and ((gen_13.eventually hh).and (gen_23.eventually hh)))
  exact ⟨a.fst,ha.left,ga,F.trans (hr ha.right) (F.symm (hs ha.right))⟩

/- Dense constituent representatives. Only the original bound for F is used. -/
include mF in
theorem representative_below {κ : Cardinal.{u}} (bound : Supports κ F)
    (t : Path P → ℕ → X) (ht : Name t)
    (h : ∀ᶠ a in gen (P × P), ∀ n, ∃ j, F.r (t a.fst n) (t a.snd j))
    (p : P) (n : ℕ) :
    ∃ q ≤ p, ∃ (Q : Type u) (_ : Preorder Q) (_ : Nonempty Q), #Q ≤ κ ∧
      ∃ s : Path Q → X, Name s ∧
        ∀ᶠ a in gen (P × Q), a.fst.Thru q → F.r (t a.fst n) (s a.snd) := by
  have hn (i : ℕ) := ht.comp (measurable_pi_apply i)
  obtain ⟨⟨q,r⟩,le,j,hj⟩ := Nice.some_below
    (f := fun a : Path (P × P) => fun j => F.r (t a.fst n) (t a.snd j))
    (fun j => ((hn n).prod (hn j)) _ mF) (h.mono fun _ ha => ha n) (p,p)
  have hs := local_stable mF (t := fun a => t a n) (s := fun a => t a j) (hn n) q r hj
  let : Nonempty (Iic q) := ⟨⟨q,le_rfl⟩⟩
  obtain ⟨Q,o,e,k,s,ns,_,matchQ⟩ := bound (Iic q) _ ((hn n).cone q) hs
  exact ⟨q,le.1,Q,o,e,k,s,ns,cone_back q (((hn n).prod ns) _ mF) matchQ⟩

end
end Pins
#print axioms Pins.representative_below
