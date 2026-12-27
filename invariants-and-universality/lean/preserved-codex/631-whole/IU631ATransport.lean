import IU631AMixed
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


theorem makeU {F : M.obj → M.obj} (d : V (base M) F)
    (ne : ∃ x, M.mem x A)
    (r : ∀ B, full M.mem B A → ∀ y, M.mem y A → ∃ X, Size n B X ∧ F X = y) :
    Unordered n A := by
  obtain ⟨x,hx⟩ := ne
  let G := fun t => if M.mem (F t) A then F t else x
  obtain ⟨D,hD⟩ := sizeSet n A
  have v : V (base M) G := V.ite (d.mem (V.const _)) d (V.const _)
  obtain ⟨g,hg,ge⟩ := graph_exists_on D (B:=fun y => M.mem y A) v
    (by intro t _; unfold G; split <;> assumption)
  refine ⟨g,?_,?_⟩
  · rwa [show (fun t => M.mem t D) = Size n A from funext fun _ => propext (hD _)] at hg
  intro B hB y hy
  obtain ⟨t,ht,rfl⟩ := r B hB y hy
  have b := ge t ((hD _).mpr ⟨fun _ m => hB.1 _ (ht.1 _ m),ht.2⟩)
  rw [show G t = F t from ite_eq_left hy] at b
  exact ⟨t,ht,b⟩

theorem carry (h : Equinumerous M A B) (ne : ∃ y, M.mem y B)
    (u : Unordered n A) : Unordered n B := by
  obtain ⟨g,m,i,o⟩ := h.reads
  let pull := fun t => cutSet M A (fun x => M.mem (read M g x) t)
  have p (t x) : M.mem x (pull t) ↔ M.mem x A ∧ M.mem (read M g x) t :=
    cut_mem A (p:=fun x => M.mem (read M g x) t) (by fo) x
  have d : V (base M) pull := by unfold pull; apply cutDef (V.const _); fo
  have eq (t) (s : M.sub t B) : Equinumerous M (pull t) t := by
    apply Equinumerous.of_definable ((V.const g).rd (V.root M))
    · exact fun _ hx => ((p _ _).mp hx).2
    · exact fun _ _ hx hy => i _ _ ((p _ _).mp hx).1 ((p _ _).mp hy).1
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := o _ (s _ hy)
      exact ⟨x,(p _ _).mpr ⟨hx,hy⟩,rfl⟩
  obtain ⟨W,w,r⟩ := u
  apply makeU ((V.const g).rd ((V.const W).rd d)) ne
  intro Y hY y hy
  have f : full M.mem (pull Y) A := ⟨fun _ hx => ((p _ _).mp hx).1,
    (h.trans hY.2).trans (eq Y hY.1).symm⟩
  obtain ⟨x,hx,rfl⟩ := o y hy
  obtain ⟨X,b,a⟩ := r _ f _ hx
  obtain ⟨T,e⟩ := IU823FO.replace X ((V.const g).rd (V.root M))
  have l : M.sub T Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (e y).mp hy
    exact ((p _ _).mp (b.1 _ hx)).2
  have q : pull T = X := by
    apply M.ext
    intro t
    rw [p,e]
    constructor
    · rintro ⟨ht,z,hz,w⟩
      exact (i _ _ ht ((p _ _).mp (b.1 _ hz)).1 w).symm ▸ hz
    · exact fun ht => ⟨((p _ _).mp (b.1 _ ht)).1,t,ht,rfl⟩
  refine ⟨T,⟨l,b.2.trans (q ▸ eq T (fun _ ht => hY.1 _ (l _ ht)))⟩,?_⟩
  rw [q,read_spec w a]

theorem shiftGraph (o : M.mem M.omega K) (k : (model M).ordinal K)
    (h : (model M).quotient M.omega M.empty (1 : N M).v A)
    (u : Unordered n (cart M A K)) : Unordered n (ProdQ M K) := by
  obtain ⟨_,F,_,w,e,_⟩ := supportGraphTagged (K:=K) ((quotient_iff _).mp h)
  obtain ⟨q,hq⟩ := qPoint M
  exact carry (Equinumerous.symm ⟨F,w,e⟩)
    ⟨_,(cart_spec (M:=M) _ _ _).mpr ⟨q,M.empty,rfl,hq,(k.1 _ o).1 _ M.infinity.1.1⟩⟩ u

theorem lowPos (ad : AD M) (k : (model M).ordinal K) (o : M.mem M.omega K)
    (init : ∀ a, M.mem a K → ¬ (model M).full K a)
    (cf : (model M).omegaCofinal M.omega K) (p : (model M).partition M.omega K P)
    (h : ∃ f, Rule (three M) K P f) : Unordered (three M) (ProdQ M K) := by
  obtain ⟨Q,hQ⟩ := quotient_exists M
  obtain ⟨f,r⟩ := h
  exact shiftGraph o k hQ (ternaryU (printed_open_window_three ad hQ k o init cf p (rule3 r)))

theorem omegaEq (p : OmegaProduct M P) : P = ProdQ M M.omega := by
  apply M.ext
  intro x
  rw [p,ProdQ,cart_spec]
  constructor
  · rintro ⟨a,b,u,v,h⟩
    exact ⟨a,b,(op_iff M _ _ _).mp h,u,v⟩
  · rintro ⟨a,b,h,u,v⟩
    exact ⟨a,b,u,v,(op_iff M _ _ _).mpr h⟩

end IU631Arbitrary
