import CE321AD
import IU311Carriers
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {I r : M.obj}

theorem indWell (W : Well M I r) {p : M.obj → Prop} (d : D (base M) p)
    (step : ∀ i, M.mem i I → (∀ j, M.mem j I → M.atPair r j i → p j) → p i) :
    ∀ i, M.mem i I → p i := by
  intro i hi
  apply byContradiction; intro bad
  obtain ⟨B,H⟩ := sep I d.neg
  obtain ⟨j,hj,m⟩ := W.least B (fun _ h => ((H _).mp h).1) i ((H _).mpr ⟨hi,bad⟩)
  obtain ⟨h,n⟩ := (H _).mp hj
  exact n (step j h fun k hk e => byContradiction fun u => m k ((H k).mpr ⟨hk,u⟩) e)

def RecVal (M : Model.{u}) (I r i f v : M.obj) :=
  ∀ z, M.mem z v ↔ ∃ j, M.mem j I ∧ M.atPair r j i ∧ z = read M f j
def Sol (M : Model.{u}) (I r i v : M.obj) :=
  ∃ f, RecVal M I r i f v ∧ ∀ j, M.mem j I → M.atPair r j i →
    RecVal M I r j f (read M f j)
def code (M : Model.{u}) (I r i : M.obj) := pick M.empty (Sol M I r i)
theorem vCode (I r : M.obj) (d : V A f) : V A (fun t => code M I r (f t)) := by
  unfold code Sol RecVal
  apply V.pick (V.const _)
  ob

theorem prior (W : Well M I r) (hx : M.mem x I) (hy : M.mem y I)
    (e : M.atPair r y x) (H : ∀ j, M.mem j I → M.atPair r j x →
    RecVal M I r j z (read M z j)) : Sol M I r y (read M z y) :=
  ⟨z,H y hy e,fun i hi g => H i hi (W.trans i y x hi hy hx g e)⟩

theorem solve (W : Well M I r) :
    ∀ x, M.mem x I → Sol M I r x (code M I r x) ∧ ∀ v, Sol M I r x v → v = code M I r x := by
  refine indWell W (p:=fun x => Sol M I r x (code M I r x) ∧ ∀ v, Sol M I r x v → v = code M I r x) ?_ ?_
  · unfold Sol RecVal
    repeat' first | objstep | with_reducible apply vCode
  intro i hi ih
  let p := code M I r
  have dp : V (base M) p := vCode I r (V.root _)
  let g := graph M I p
  have exchange (j v f) (hj : M.mem j I)
      (le : j = i ∨ M.atPair r j i) (H : RecVal M I r j f v)
      (F : ∀ k, M.mem k I → M.atPair r k j → RecVal M I r k f (read M f k)) :
      RecVal M I r j g v := by
    intro t; rw [H t]
    apply exists_congr; intro k
    apply and_congr_right; intro hk
    apply and_congr_right; intro R
    have u := (ih k hk (le.elim (fun e => e ▸ R) (W.trans _ _ _ hk hj hi R))).2 _
      (prior W hj hk R F)
    exact iff_of_eq (congrArg (fun b => t = b) (u.trans (read_graph dp hk).symm))
  let J := cut M I fun j => M.atPair r j i
  let v := img M J p
  have a : RecVal M I r i g v := by
    intro t; rw [show v = img M J p from rfl,mem_img _ dp]
    apply exists_congr; intro j; unfold J
    rw [mem_cut _ (by ob), and_assoc]
    apply and_congr_right; intro hj; unfold g; rw [read_graph dp hj]
  have b : Sol M I r i v := by
    refine ⟨g,a,?_⟩
    intro j hj e
    obtain ⟨f,H,F⟩ := (ih j hj e).1
    unfold g; rw [read_graph dp hj]
    exact exchange j _ f hj (.inr e) H F
  have unique (w) (hw : Sol M I r i w) : w = v := by
    obtain ⟨f,H,F⟩ := hw
    exact M.ext _ _ fun z => (exchange i _ f hi (.inl rfl) H F z).trans (a z).symm
  have eq : code M I r i = v := pick_spec b unique
  rw [eq]; exact ⟨b,unique⟩

theorem code_mem (W : Well M I r) (hx : M.mem x I) (z : M.obj) :
    M.mem z (code M I r x) ↔ ∃ y, M.mem y I ∧ M.atPair r y x ∧ z = code M I r y := by
  obtain ⟨f,H,F⟩ := (solve W x hx).1
  rw [H z]; apply exists_congr; intro y
  apply and_congr_right; intro hy; apply and_congr_right; intro e
  rw [(solve W y hy).2 _ (prior W hx hy e F)]

theorem collapse (W : Well M I r) :
    ∃ J g, M.Ordinal J ∧ (∀ j, M.mem j J → M.mem (read M g j) I) ∧
      (∀ i, M.mem i I → ∃ j, M.mem j J ∧ read M g j = i) := by
  let p := code M I r
  have d : V (base M) p := vCode _ _ (V.root _)
  have lt {x y} (h : M.mem x I) (k : M.mem y I) (e : M.atPair r x y) :
      M.mem (p x) (p y) := (code_mem W k _).mpr ⟨_,h,e,rfl⟩
  have inj {x y} (h : M.mem x I) (k : M.mem y I) (e : p x = p y) : x = y := by
    rcases W.cmp x y h k with u|u|u
    · have t := lt h k u; rw [e] at t; exact (IU311Internal.no_self M _ t).elim
    · exact u
    · have t := lt k h u; rw [e] at t; exact (IU311Internal.no_self M _ t).elim
  let q := fun j => pick M.empty fun i => M.mem i I ∧ j = p i
  have dq : V (base M) q := by
    unfold q p
    apply V.pick (V.const _); repeat' first | objstep | with_reducible apply vCode
  let J := img M I p
  have incl (i) (hi : M.mem i I) : M.mem (p i) J := (mem_img _ d _).mpr ⟨_,hi,rfl⟩
  have back (i) (hi : M.mem i I) : read M (graph M J q) (p i) = i := by
    rw [read_graph dq (incl i hi)]
    exact pick_spec ⟨hi,rfl⟩ fun j e => inj e.1 hi e.2.symm
  refine ⟨J,graph M J q,⟨?_,?_,?_⟩,?_,fun i hi => ⟨_,incl i hi,back i hi⟩⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (mem_img _ d _).mp hx
    obtain ⟨j,hj,_,rfl⟩ := (code_mem W hi _).mp hy
    exact incl _ hj
  · intro x hx y hy z hz
    obtain ⟨i,hi,rfl⟩ := (mem_img _ d _).mp hx
    obtain ⟨j,hj,a,rfl⟩ := (code_mem W hi _).mp hy
    obtain ⟨k,hk,b,rfl⟩ := (code_mem W hj _).mp hz
    exact lt hk hi (W.trans _ _ _ hk hj hi b a)
  · intro x y hx hy
    obtain ⟨i,hi,rfl⟩ := (mem_img _ d _).mp hx
    obtain ⟨j,hj,rfl⟩ := (mem_img _ d _).mp hy
    rcases W.cmp _ _ hi hj with u|rfl|u
    · exact .inr (.inl (lt hi hj u))
    · exact .inl rfl
    · exact .inr (.inr (lt hj hi u))
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := (mem_img _ d _).mp hj
    rwa [back i hi]

end CE321.Bridge
