import IU225Price
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Shuffle
open IU225.Avoid IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {a l w g c d : M.obj} {b n j i t k : N M}
variable {Γ : Type u} {A : Ctx M Γ}

theorem largeBudget (h : Budget a l k) (n r : N M) :
    ∃ b, k ≤ b ∧ r ≤ b ∧ (∀ i, i < n → val M l i ≤ b) ∧
      cost a l b n ≤ powTwo (cut b k) := by
  apply D.ind (r:=fun r => ∃ b, k ≤ b ∧ r ≤ b ∧
    (∀ i, i < n → val M l i ≤ b) ∧ cost a l b n ≤ powTwo (cut b k)) _ _ _ r
  · unfold cost Has powTwo; fx
  · obtain ⟨b,u,v,q⟩ := h n
    exact ⟨b,u,zle _,v,q⟩
  · rintro r ⟨b,u,v,q,z⟩
    refine ⟨S b,ll u (.inr (IU823FO.next _)),monoS v,
      fun i hi => ll (q _ hi) (.inr (IU823FO.next _)),?_⟩
    rw [scale _ _ q,liftCut u,powerS]
    exact tmon z

theorem prefixCost (a l : M.obj) (b : N M) (h : i ≤ j) :
    cost a l b i ≤ cost a l b j := by
  apply D.ind (r:=fun j => i ≤ j → cost a l b i ≤ cost a l b j) _ _ _ j h
  · unfold cost Has powTwo; fx
  · intro t; rw [anti t (zle _)]; exact refl _
  intro j ih t
  rcases t with rfl|u
  · exact refl _
  apply ll (ih (ltS.mp u))
  rw [costS]; split
  · exact leP _ _
  · exact refl _

theorem Packed.budget (p : Packed M a l w c d) (h : ∀ j, val M l j ≤ val M w j)
    (u : Budget a l k) : Budget c d k := by
  intro n
  obtain ⟨b,t,r,_,e⟩ := largeBudget u n (reach M w n)
  have v (i) (hi : i < n) : val M w i ≤ b :=
    ll (.inr ((reach_spec w n).2 i hi)) r
  refine ⟨b,t,fun i hi => ?_,?_⟩
  · obtain ⟨j,z,hj,k,rfl⟩ := tile_exists l w n (tll hi (rises _ _ _))
    rw [(p j z k).1]; exact v j hj
  apply ll (prefixCost c d b (rises l w n))
  rw [exactCost p h v]; exact e

theorem sizeD (l w : M.obj) {i : Γ → N M} (u : Num A i) :
    Num A (fun z => size M l w (i z)) := by unfold size powTwo; fx
theorem tileD (l w : M.obj) {i t : Γ → N M} (u : Num A i) (q : Num A t) :
    Num A (fun z => tile M l w (i z) (t z)) := by unfold tile first size powTwo; fx
syntax "tiling" : tactic
macro_rules
 | `(tactic| tiling) => `(tactic| repeat' first
      | with_reducible apply sizeD
      | with_reducible apply tileD | with_reducible apply fillD | fo4)

theorem makePacked (a l w : M.obj) : ∃ c d, Packed M a l w c d := by
  let live := fun z => ∃ j t, t < size M l w j ∧ z = tile M l w j t ∧ Has a j
  let valAt := fun z n => ∃ j t, t < size M l w j ∧ z = tile M l w j t ∧ n = val M w j
  have e := collect_spec (M:=M) (P:=live) (by unfold live Has; tiling)
  obtain ⟨d,f⟩ := code (f:=fun z => pick (0 : N M) (valAt z))
    (by apply Num.pick; unfold valAt; tiling)
  refine ⟨collect M live,d,fun j t u => ⟨?_,?_⟩⟩
  · rw [f]
    apply pick_spec
    · exact ⟨j,t,u,rfl,rfl⟩
    rintro n ⟨k,i,v,h,rfl⟩
    rw [(tile_unique u v h).1]
  rw [e]
  constructor
  · rintro ⟨k,i,v,h,b⟩
    rwa [(tile_unique u v h).1]
  · exact fun b => ⟨j,t,u,rfl,b⟩

def Reads (g : M.obj) (source dest : Real M) :=
  ∀ i, Has source.v (val M g i) ↔ Has dest.v i
theorem reads_exists (g : M.obj) (x : Real M) : ∃ y : Real M, Reads g x y := by
  obtain ⟨z,h⟩ := sep (M:=M) M.omega (p:=fun t => Has x.v (val M g (asN M t)))
    (by unfold Has; fd)
  exact ⟨⟨z,fun _ e => ((h _).mp e).1⟩,fun i =>
    (show M.mem i.v z ↔ _ by rw [h,asN_v,and_iff_right i.ok]).symm⟩

/-- Pull an arbitrary full event along an internally coded injection of bit sites.
No restriction to Borel events, external naturals, or finite shuffles. -/
theorem transfer {P Q : Real M → Prop} (inj : Inject M g)
    (h : ∀ x y, Reads g x y → P y → Q x) (u : Full P) : Full Q := by
  intro k
  obtain ⟨a,l,b,t,q⟩ := u k
  obtain ⟨w,e⟩ := code (M:=M) (f:=fun j => reach M g (val M l j)) (by unfold reach; fx)
  have width (j) : Wide M g (val M l j) (val M w j) := by
    rw [e]; exact reach_spec _ _
  obtain ⟨c,d,p⟩ := makePacked a l w
  let bitAt := fun z => ∃ j t, t < size M l w j ∧ lo z = tile M l w j t ∧
    Fill M g b j (val M l j) (val M w j) t (hi z)
  have sp := collect_spec (P:=bitAt) (M:=M) (by unfold bitAt; tiling)
  refine ⟨c,d,collect M bitAt,p.budget (fun i => (width i).1) t,fun x hx => ?_⟩
  obtain ⟨y,f⟩ := reads_exists g x
  obtain ⟨j,hj,m⟩ := q y (mt (h x y f) hx)
  obtain ⟨i,r,lifted⟩ := expand (r:=x.v) inj (width j) b j
    (fun z hz => (f z).trans (m z hz))
  refine ⟨_,(p _ _ r).2.mpr hj,fun z hz => ?_⟩
  rw [(p _ _ r).1] at hz
  rw [sp]
  unfold bitAt; rw [lo_cp,hi_cp]
  refine (lifted z hz).trans ⟨fun a => ⟨j,i,r,rfl,a⟩,?_⟩
  rintro ⟨j',i',r',v,a⟩
  obtain ⟨rfl,rfl⟩ := tile_unique r r' v
  exact a
end IU225.Shuffle
