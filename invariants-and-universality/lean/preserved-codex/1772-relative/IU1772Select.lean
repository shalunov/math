import IU1772Table
/-! Single-valued selection with a fallback at undecided or inconsistent coordinates. All conditions can be used, including those outside the supplied filter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)

variable {N : ZFSet.{u}} {A : Type (u+1)} {c : Env N A} (U : Space N)

def Seen (N D a b : ZFSet.{u}) : Prop :=
  (∃ x ∈ N, (∃ p ∈ N, (∃ v ∈ N, (a = pair x p ∧ (v = pair x b ∧ pair v p ∈ D)))))

include U in
def Test.Seen {D a b : A → ZFSet.{u}}
    (hD : Slot c D) (ha : Slot c a) (hb : Slot c b) :
    Test c (fun w => Seen N (D w) (a w) (b w)) :=
  (Test.ex (Test.ex (Test.ex (Test.and (Test.pairIs U Slot.new.up.up Slot.new.up ha.up.up.up) (Test.and
    (Test.pairIs U Slot.new.up.up hb.up.up.up Slot.new) (Test.edge U Slot.new Slot.new.up hD.up.up.up))))))

def UniqueAt (N D Y a b : ZFSet.{u}) : Prop :=
  (Seen N D a b ∧ (∀ t ∈ Y, (Seen N D a t → t = b)))

include U in
def Test.UniqueAt {D Y a b : A → ZFSet.{u}}
    (hD : Slot c D) (hY : Slot c Y) (ha : Slot c a) (hb : Slot c b) :
    Test c (fun w => UniqueAt N (D w) (Y w) (a w) (b w)) :=
  (Test.and (Test.Seen U hD ha hb) (Test.every U hY (Test.imp (Test.Seen U hD.up ha.up Slot.new) (Test.eq
    Slot.new hb.up))))

def EntryAt (N D Y e z : ZFSet.{u}) : Prop :=
  (∃ a ∈ N, (∃ b ∈ N, (z = pair a b ∧ (UniqueAt N D Y a b ∨ (b = e ∧ (¬ (∃ t ∈ Y, UniqueAt N D Y a t)))))))

include U in
def Test.EntryAt {D Y e z : A → ZFSet.{u}}
    (hD : Slot c D) (hY : Slot c Y) (he : Slot c e) (hz : Slot c z) :
    Test c (fun w => EntryAt N (D w) (Y w) (e w) (z w)) :=
  (Test.ex (Test.ex (Test.and (Test.pairIs U Slot.new.up Slot.new hz.up.up) (Test.or (Test.UniqueAt U
    hD.up.up hY.up.up Slot.new.up Slot.new) (Test.and (Test.eq Slot.new he.up.up) (Test.not (Test.someIn U
    hY.up.up (Test.UniqueAt U hD.up.up.up hY.up.up.up Slot.new.up.up Slot.new))))))))


include U in
theorem selector {D X Y : ZFSet.{u}} (hd : D ∈ N) (hx : X ∈ N) (hy : Y ∈ N) (hne : Nonvoid Y) :
    ∃ H ∈ N, IsFunc X Y H ∧
      ∀ a ∈ X, ∀ b ∈ Y, UniqueAt N D Y a b → pair a b ∈ H := by
  obtain ⟨e,he,_⟩ := hne
  have par := (two hd hy).cons (U.down hy he)
  obtain ⟨H,hH,h⟩ := select U (U.prod hx hy) par (Test.EntryAt U
    (parameter par 1) (parameter par 2) (parameter par 0) input)
  have entry (a b : ZFSet.{u}) : pair a b ∈ H ↔ a ∈ X ∧ b ∈ Y ∧
      (UniqueAt N D Y a b ∨ b = e ∧ ¬ ∃ t ∈ Y, UniqueAt N D Y a t) := by
    rw [h,pair_mem_prod]
    constructor
    · rintro ⟨⟨ha,hb⟩,c,_,d,_,eq,k⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      exact ⟨ha,hb,k⟩
    · rintro ⟨ha,hb,k⟩
      exact ⟨⟨ha,hb⟩,a,U.down hx ha,b,U.down hy hb,rfl,k⟩
  refine ⟨H,hH,⟨fun z hz => ((h z).mp hz).1,?_⟩,
    fun a ha b hb k => (entry _ _).mpr ⟨ha,hb,.inl k⟩⟩
  intro a ha
  by_cases w : ∃ b ∈ Y, UniqueAt N D Y a b
  · obtain ⟨b,hb,k⟩ := w
    refine ⟨b,(entry _ _).mpr ⟨ha,hb,.inl k⟩,?_⟩
    intro c hc
    obtain ⟨_,hy',u|⟨_,n⟩⟩ := (entry a c).mp hc
    · exact k.2 c hy' u.1
    · exact (n ⟨b,hb,k⟩).elim
  · refine ⟨e,(entry _ _).mpr ⟨ha,he,.inr ⟨rfl,w⟩⟩,?_⟩
    intro c hc
    obtain ⟨_,hc',u|⟨eq,_⟩⟩ := (entry _ _).mp hc
    · exact (w ⟨c,hc',u⟩).elim
    · exact eq

variable (B : GroundZF M) {G : Set P.Conditions} (hG : Generic P G)
include B hG in
theorem function_cover {X Y F : ZFSet.{u}} (hx : X ∈ M) (hy : Y ∈ M) (hne : Nonvoid Y)
    (hf : F ∈ extension P G) (single : ∀ a b c, pair a b ∈ F → pair a c ∈ F → b = c) :
    ∃ H ∈ M, IsFunc (prod X P.carrier) Y H ∧
      ∀ x ∈ X, ∀ y ∈ Y, pair x y ∈ F → ∃ p ∈ G, pair (pair x p.val) y ∈ H := by
  have W := ground_space P B
  have hxy := W.prod hx hy
  obtain ⟨D,hd,_,e⟩ := reading P B hG hxy hf
  obtain ⟨H,hH,f,hit⟩ := selector W hd (W.prod hx P.carrier_mem) hy hne
  refine ⟨H,hH,f,?_⟩
  intro x ex y ey he
  have eh := pair_mem_prod.mpr ⟨ex,ey⟩
  obtain ⟨p,hp,v⟩ := (e _ eh).mp he
  refine ⟨p,hp,hit _ (pair_mem_prod.mpr ⟨ex,p.property⟩) _ ey
    ⟨⟨x,P.down hx ex,_,P.down P.carrier_mem p.property,_,P.down hxy eh,rfl,rfl,v⟩,?_⟩⟩
  rintro t ht ⟨a,_,b,_,z,_,eq,rfl,d⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact single x t y ((e _ (pair_mem_prod.mpr ⟨ex,ht⟩)).mpr ⟨p,hp,d⟩) he

include B hG in
theorem cofinal_cover {D R F : ZFSet.{u}} (hd : D ∈ M) (hr : R ∈ M) (hne : Nonvoid R)
    (hf : F ∈ extension P G) (cof : Cofinal D R F) :
    ∃ H ∈ M, Cofinal (prod D P.carrier) R H := by
  have single : ∀ a b c, pair a b ∈ F → pair a c ∈ F → b = c :=
    fun a _ _ h k => (cof.1.2 a (pair_mem_prod.mp (cof.1.1 h)).1).unique h k
  obtain ⟨H,hH,f,hit⟩ := function_cover P B hG hd hr hne hf single
  refine ⟨H,hH,f,?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,e,h⟩ := cof.2 _ hy
  obtain ⟨p,_,k⟩ := hit _ hx _ hz e
  exact ⟨_,pair_mem_prod.mpr ⟨hx,p.property⟩,z,hz,k,h⟩

end MixedBV.Ground.Relative
end
