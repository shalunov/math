import IU641FOLabel

open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def Full (M : Model.{u}) (X B : M.obj) :=
  M.sub B X ∧ ∃ F, Bijection M F X B

def triple (M : Model.{u}) (a b c : M.obj) :=
  M.sUnion (M.pair (M.pair a b) (M.pair c c))

theorem triple_mem (M : Model.{u}) (a b c t : M.obj) :
    M.mem t (triple M a b c) ↔ t = a ∨ t = b ∨ t = c := by
  rw [triple,M.union_spec]
  constructor
  · rintro ⟨s,h,g⟩
    rcases (M.pair_spec _ _ _).mp h with rfl|rfl
    · exact ((M.pair_spec _ _ _).mp g).elim Or.inl (Or.inr ∘ Or.inl)
    · exact .inr (.inr (((M.pair_spec _ _ _).mp g).elim id id))
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.pair_spec _ _ _).mpr (.inr rfl)⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

def Three (M : Model.{u}) (X T : M.obj) :=
  ∃ a b c, M.mem a X ∧ M.mem b X ∧ M.mem c X ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = triple M a b c

def triples (M : Model.{u}) (X : M.obj) :=
  pick M.empty fun S => ∀ t, M.mem t S ↔ Three M X t

theorem threeD {X T : Γ → M.obj} (hx : V A X) (ht : V A T) :
    D A (fun a => Three M (X a) (T a)) := by
  unfold Three triple
  fo

theorem Three.sub {X T : M.obj} (h : Three M X T) : M.sub T X := by
  obtain ⟨a,b,c,ha,hb,hc,_,_,_,rfl⟩ := h
  intro z hz
  rcases (triple_mem _ _ _ _ _).mp hz with rfl|rfl|rfl <;> assumption

theorem Three.mono {X Y T : M.obj} (h : Three M X T) (s : M.sub X Y) : Three M Y T := by
  obtain ⟨a,b,c,ha,hb,hc,rest⟩ := h
  exact ⟨a,b,c,s a ha,s b hb,s c hc,rest⟩

theorem triples_spec (M : Model.{u}) (X t : M.obj) : M.mem t (triples M X) ↔ Three M X t := by
  apply pick_set
  obtain ⟨B,h⟩ := sep (M.power X) (threeD (V.const X) (V.root M))
  exact ⟨B,fun z => (h z).trans ⟨And.right,fun e => ⟨(M.power_spec _ _).mpr e.sub,e⟩⟩⟩

def Colors (M : Model.{u}) (X J B : M.obj) :=
  ∀ y, M.mem y X → ∃ T, Three M B T ∧ read M J T = y

def FixedJ (M : Model.{u}) (X J : M.obj) :=
  GraphOn M J (triples M X) X ∧ ∀ B, Full M X B → Colors M X J B

def IsFirst {M : Model.{u}} (p : N M → Prop) (n : N M) :=
  p n ∧ ∀ k, k < n → ¬ p k

theorem first_unique {p : N M → Prop} {i j : N M} (h : IsFirst p i) (g : IsFirst p j) : i = j := by
  rcases total i j with (rfl|a)|a
  · rfl
  · exact (g.2 i a h.1).elim
  · exact (h.2 j a g.1).elim

theorem first_exists {p : N M → Prop} (hd : D (base M) (fun z => p (asN M z)))
    (ex : ∃ i, p i) : ∃ i, IsFirst p i := by
  obtain ⟨b,e⟩ := sep M.omega hd
  have mem (i : N M) : M.mem i.v b ↔ p i := by rw [e,asN_v,and_iff_right i.ok]
  obtain ⟨j,hj⟩ := ex
  obtain ⟨z,hz,h⟩ := M.foundation b (fun eq => M.empty_spec _ (eq ▸ (mem j).mpr hj))
  let i : N M := ⟨z,((e z).mp hz).1⟩
  exact ⟨i,(mem i).mp hz,fun k hk hp => h k.v hk ((mem k).mpr hp)⟩

theorem graph_at {F X Y x : M.obj} (g : GraphOn M F X Y) (hx : M.mem x X) :
    M.atPair F x (read M F x) := (g.1 _).mpr ⟨x,hx,rfl⟩

theorem onto_read {F X Y : M.obj} (g : OntoGraph M F X Y) :
    (∀ x, M.mem x X → M.mem (read M F x) Y) ∧
    ∀ y, M.mem y Y → ∃ x, M.mem x X ∧ read M F x = y := by
  have val (x y) (e : M.atPair F x y) : M.mem x X ∧ M.mem y Y ∧ read M F x = y := by
    obtain ⟨a,b,h,ha,hb⟩ := g.1 _ e
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) h
    obtain ⟨z,hz,u⟩ := g.2.1 x ha
    exact ⟨ha,hb,(pick_spec (b:=M.empty) (p:=M.atPair F x) hz u).trans (u y e).symm⟩
  constructor
  · intro x hx
    obtain ⟨y,h,_⟩ := g.2.1 x hx
    rw [(val x y h).2.2]
    exact (val x y h).2.1
  · intro y hy
    obtain ⟨x,e⟩ := g.2.2 y hy
    exact ⟨x,(val x y e).1,(val x y e).2.2⟩

theorem empty_real (M : Model.{u}) : M.mem M.empty (cantor M) :=
  (M.power_spec _ _).mpr fun _ h => (M.empty_spec _ h).elim

theorem basePoint (M : Model.{u}) : M.mem (cls3 M (constant M M.empty)) (X3 M) :=
  (X3_spec M _).mpr ⟨_,constant_over (empty_real M),rfl⟩

end IU641.FO
