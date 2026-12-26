import IU633Family
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {K X Y Z F U Q A P : M.obj}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

/-- The ordinary ZF arithmetic used below, with no reference to Q or A. -/
def small (M : Model.{u}) (K X : M.obj) := ∃ b, M.mem b K ∧ into M X b
def embedsOrder (M : Model.{u}) (X Y : M.obj) :=
  ∃ g, ∀ x, M.mem x X → M.mem (read M g x) Y ∧
    ∀ y, M.mem y X → M.mem y x → M.mem (read M g y) (read M g x)
def shortSeg (M : Model.{u}) (K X : M.obj) := ∃ b, M.mem b K ∧ embedsOrder M X b
theorem embedsDef {x y : Γ → M.obj} (u : V C x) (v : V C y) :
    D C (fun t => embedsOrder M (x t) (y t)) := by
  unfold embedsOrder; fo
theorem extend {b c : M.obj} (a : embedsOrder M X b) (t : M.sub b c) :
    embedsOrder M X c := by
  obtain ⟨g,h⟩ := a
  exact ⟨g,fun x hx => ⟨t _ (h x hx).1,(h x hx).2⟩⟩
theorem identityOrder (t : M.sub X Y) : embedsOrder M X Y := by
  obtain ⟨g,eg,h⟩ := formEmb (M:=M) (X:=X) (Y:=Y) (V.root M) t (fun _ _ _ _ e => e)
  have eq {x} (hx : M.mem x X) : read M g x = x :=
    eg.1.2.1 (read_mem (M:=M) eg.1 hx).2 (h _ hx)
  exact ⟨g,fun x hx => by rw [eq hx]; exact ⟨t _ hx,fun y hy s => by rw [eq hy]; exact s⟩⟩
structure Arithmetic (M : Model.{u}) (K : M.obj) : Prop where
  ord : (model M).ordinal K
  infinite : M.mem M.omega K
  initial : ¬ small M K K
  size : ∀ X, M.sub X K → ¬ (model M).full K X → shortSeg M K X
  times : ∀ D X, (model M).count M.omega D → M.sub X K → shortSeg M K X → small M K (cart M D X)
  bounded : ∀ J b, (model M).count M.omega J → M.mem b K →
    (∀ X, M.mem X J → M.sub X K ∧ embedsOrder M X b) → small M K (M.sUnion J)

theorem incl (s : M.sub X Y) : into M X Y := by
  obtain ⟨g,h,_⟩ := formEmb (M:=M) (X:=X) (Y:=Y) (V.root M) s (fun _ _ _ _ e => e)
  exact ⟨g,h⟩
theorem compose (a : into M X Y) (b : into M Y Z) : into M X Z := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  have l {x} (h : M.mem x X) := read_mem (M:=M) hf.1 h
  have r {x} (h : M.mem x X) := read_mem (M:=M) hg.1 (l h).1
  obtain ⟨k,hk,_⟩ := formEmb (M:=M) (X:=X) (Y:=Z)
    ((V.const g).rd ((V.const f).rd (V.root M))) (fun _ h => (r h).1) (by
      intro x y hx hy e
      have v := (r hx).2
      rw [e] at v
      have u := hg.2 _ _ _ v (r hy).2
      have p := (l hx).2
      rw [u] at p
      exact hf.2 _ _ _ p (l hy).2)
  exact ⟨k,hk⟩

theorem big (k : Arithmetic M K) (h : (model M).full K X) : ¬ small M K X := by
  rintro ⟨b,hb,s⟩
  obtain ⟨_,g,hg,_⟩ := h
  exact k.initial ⟨b,hb,compose ⟨g,hg⟩ s⟩

theorem union_full (k : Arithmetic M K) (sub : M.sub U K)
    (c : (model M).count M.omega X) (h : into M K (cart M X U)) : (model M).full K U := by
  apply Classical.byContradiction
  intro n
  obtain ⟨b,hb,t⟩ := k.times _ _ c sub (k.size _ sub n)
  exact k.initial ⟨b,hb,compose h t⟩

theorem ordChain (k : (model M).ordinal K) {x y} (a : M.mem x K) (b : M.mem y K) :
    x = y ∨ M.mem x y ∨ M.mem y x := by
  obtain ⟨z,hz,h⟩ := k.2 (M.pair x y) (by
    intro t ht
    rcases (M.pair_spec _ _ _).mp ht with rfl|rfl <;> assumption)
    ⟨x,(M.pair_spec _ _ _).mpr (.inl rfl)⟩
  rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
  · exact (h y ((M.pair_spec _ _ _).mpr (.inr rfl))).imp_right Or.inl
  · exact (h x ((M.pair_spec _ _ _).mpr (.inl rfl))).imp Eq.symm Or.inr

theorem chain (k : Arithmetic M K) {x y} (a : M.mem x K) (b : M.mem y K) :
    x = y ∨ M.mem x y ∨ M.mem y x := ordChain k.ord a b

theorem bigger (k : Arithmetic M K) {x y} (a : M.mem x K) (b : M.mem y K) :
    ∃ z, M.mem z K ∧ M.sub x z ∧ M.sub y z := by
  rcases chain k a b with rfl|l|l
  · exact ⟨x,a,fun _ t => t,fun _ t => t⟩
  · exact ⟨y,b,(k.ord.1 _ b).2 _ l,fun _ t => t⟩
  · exact ⟨x,a,fun _ t => t,(k.ord.1 _ a).2 _ l⟩

def snd (M : Model.{u}) (z : M.obj) := pick M.empty fun b => ∃ a, z = M.ordered a b
theorem sndOp (x y : M.obj) : snd M (M.ordered x y) = y := by
  unfold snd; apply pick_spec ⟨x,rfl⟩
  rintro _ ⟨_,he⟩
  exact (op_inj (M:=M) he).2.symm
theorem sndDef {z : Γ → M.obj} (d : V C z) : V C (fun a => snd M (z a)) := by
  unfold snd; apply V.pick (V.const _); fo

def tagsOf (M : Model.{u}) (F : M.obj) := img M F (snd M)
theorem tagsOf_mem (a : inside M Q K A F) (B : M.obj) :
    M.mem B (tagsOf M F) ↔ ∃ R, M.mem (M.ordered R B) F := by
  rw [tagsOf,img_mem _ (sndDef (V.root _))]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨R,b,rfl,_⟩ := a _ hx
    rw [sndOp]
    exact ⟨_,hx⟩
  · rintro ⟨R,h⟩
    exact ⟨_,h,(sndOp _ _).symm⟩

theorem rect {R B} (a : inside M Q K A F) (h : M.mem (M.ordered R B) F) :
    (model M).full Q R ∧ M.sub B K ∧ M.sub (cart M R B) A := by
  obtain ⟨X,Y,eq,t⟩ := a _ h
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
  exact t

theorem tagsUnion (a : inside M Q K A F) (u : isUnion M F U) :
    M.sUnion (tagsOf M F) = U := by
  apply M.ext
  intro t
  rw [M.union_spec,u]
  constructor
  · rintro ⟨b,hb,ht⟩
    obtain ⟨R,h⟩ := (tagsOf_mem a _).mp hb
    exact ⟨_,_,h,ht⟩
  · rintro ⟨R,b,h,ht⟩
    exact ⟨_,(tagsOf_mem a _).mpr ⟨_,h⟩,ht⟩

theorem intoDef {x y : Γ → M.obj} (u : V C x) (v : V C y) :
    D C (fun t => into M (x t) (y t)) := by
  unfold into IU633.M.emb IU633.M.fn IU633.M.single IU633.M.sub
  change D C (fun t => ∃ g,
    ((∀ z, M.mem z g → M.mem z (cart M (x t) (y t))) ∧
      (∀ a b c, M.mem (M.ordered a b) g → M.mem (M.ordered a c) g → b = c) ∧
      ∀ a, M.mem a (x t) → ∃ b, M.mem b (y t) ∧ M.mem (M.ordered a b) g) ∧
      ∀ a b c, M.mem (M.ordered a c) g → M.mem (M.ordered b c) g → a = b)
  unfold cart
  repeat' first | with_reducible apply V.pick (V.const _) | fo1

end IU633FO
