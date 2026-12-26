import IU323Vary
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}
variable {T : Type} {t : T} {G : CE.System T} {s r : Fin n → M.obj}

variable {o : Bool} {P : (Fin n → M.obj) → Prop}

theorem botIff (h : ¬ Collapse M G t s) (x : M.obj) :
    (G.M _).q (col M t s x) = ⊥ ↔ column M s x = ∅ := by
  constructor
  · intro e
    have k : col M t s x = zeroCol (shape M t s) :=
      byContradiction fun u => h ⟨_,u,e⟩
    exact congrArg Subtype.val k
  · intro e
    have k : col M t s x = zeroCol (shape M t s) := Subtype.ext e
    rw [k]; exact (G.M _).map_bot

theorem common (h : ¬ Collapse M G t s) (k : ¬ Collapse M G t r)
    (d : Relation M G t t s r) : support M s = support M r := by
  obtain ⟨σ,_,u⟩ := d
  apply M.ext; intro x
  rw [support_ne,support_ne,ne_eq,ne_eq,← botIff h,← botIff k,u]
  exact not_congr ⟨fun e => by rw [e,σ.bot],fun e => σ.e.injective (e.trans σ.bot.symm)⟩

def Ambig {A : CE.Shape T} (G : CE.System T) (B : A.E) :=
  ∃ D : A.E, B ≠ D ∧ (G.M A).q B = (G.M A).q D

def exc (M : Model.{u}) (G : CE.System T) (t : T) (s : Fin n → M.obj) :=
  cut M (C M) fun x => ∀ B : (shape M t s).E, column M s x = B.val → Ambig G B

theorem excMem {x : M.obj} :
    M.mem x (exc M G t s) ↔ M.mem x (C M) ∧ Ambig G (col M t s x) := by
  have d : D (base M) (fun y => ∀ B : (shape M t s).E, column M s y = B.val → Ambig G B) := by
    apply dAll; intro B
    apply D.imp
    · have z : D (base M) (fun y => ∀ i, M.mem y (s i) ↔ i ∈ B.val) := by
        apply dAll; intro i
        apply D.iff (by fo)
        by_cases h : i ∈ B.val
        · exact (D.no _).neg.congr fun _ => by simp [h]
        · exact (D.no _).congr fun _ => by simp [h]
      exact z.congr fun _ => ⟨Set.ext,fun e i => Set.ext_iff.mp e i⟩
    · by_cases h : Ambig G B
      · exact (D.no _).neg.congr fun _ => by simp [h]
      · exact (D.no _).congr fun _ => by simp [h]
  rw [exc,cut_spec _ d]
  exact and_congr_right fun _ => ⟨fun e => e _ rfl,fun e B h =>
    (show col M t s x = B from Subtype.ext h) ▸ e⟩

theorem excFinite (l : Level M o P a) (g : Rule M G t P) (hs : Point M s) (p : P s)
    (h : ¬ Collapse M G t s) (k : ¬ Emb M (C M) a) : FiniteIn M (exc M G t s) := by
  let I := {B : (shape M t s).E // Ambig G B}
  have f (B : I) : Few M (fun x => M.mem x (cell M s B.val.val)) := by
    obtain ⟨D,u,q⟩ := B.property
    have nzB : B.val ≠ zeroCol (shape M t s) := by
      intro e
      exact h ⟨D,fun w => u (e.trans w.symm),q.symm.trans
        (by rw [e]; exact (G.M _).map_bot)⟩
    exact show FiniteIn M (cell M s B.val.val) from byContradiction fun m =>
      k (switchLower l g hs p nzB u q m)
  apply (fewUnion f).mono
  intro x hx
  obtain ⟨c,d⟩ := excMem.mp hx
  exact ⟨⟨col M t s x,d⟩,memCell.mpr ⟨c,rfl⟩⟩

def sameOff (M : Model.{u}) (a b c : M.obj) := ∀ x, ¬ M.mem x c → (M.mem x a ↔ M.mem x b)
theorem fewOff (h : FiniteIn M c) (a : M.obj) : Few M (fun b => sameOff M a b c) := by
  obtain ⟨q,hq⟩ := sep (M:=M) a (p:=fun x => ¬ M.mem x c) (by fo)
  apply Few.image (F:=un M q) (fun d => ((V.const _).pair d).su) (subsets h)
  intro b hb
  obtain ⟨r,hr⟩ := sep (M:=M) b (p:=fun x => M.mem x c) (by fo)
  refine ⟨r,fun x hx => ((hr _).mp hx).2,M.ext _ _ fun x => ?_⟩
  rw [memUn,hq,hr]
  by_cases e : M.mem x c
  · simp [e]
  · simp [e,hb x e]

abbrev Mark (M : Model.{u}) (G : CE.System T) (t : T) (s : Fin n → M.obj) :=
  Σ B : CE.Fixed t n, (G.M (shape M t s)).Iso (G.M B.val)

def marked (M : Model.{u}) (G : CE.System T) (t : T) (s r : Fin n → M.obj)
    (w : Mark M G t s) :=
  shape M t r = w.1.val ∧ ∀ x, HEq ((G.M _).q (col M t r x)) (w.2.e ((G.M _).q (col M t s x)))

theorem markExists (d : Relation M G t t s r) : ∃ w, marked M G t s r w := by
  obtain ⟨σ,_,u⟩ := d
  exact ⟨⟨⟨shape M t r,rfl,rfl⟩,σ⟩,rfl,fun x => heq_of_eq (u x)⟩

theorem sameValue {A B : CE.Shape T} (G : CE.System T) (x : A.E) (y : B.E)
    (e : A = B) (d : HEq ((G.M A).q x) ((G.M B).q y))
    (h : ¬ Ambig G x) : HEq x.val y.val := by
  subst B
  have k : x = y := byContradiction fun u => h ⟨y,u,eq_of_heq d⟩
  rw [k]

theorem markFew {w : Mark M G t s} {r : Fin n → M.obj}
    (hr : Point M r) (u : marked M G t s r w) (h : FiniteIn M (exc M G t r)) (o : Bool) :
    Few M (fun z => ∃ v : Fin n → M.obj, Point M v ∧ marked M G t s v w ∧ pack M o v = z) := by
  apply (fewPack o (fun i => fewOff h (r i))).mono
  rintro z ⟨v,hv,d,rfl⟩
  refine ⟨v,fun i x hx => ?_,rfl⟩
  by_cases cx : M.mem x (C M)
  · have j : ¬ Ambig G (col M t r x) := fun m => hx (excMem.mpr ⟨cx,m⟩)
    have k := sameValue G _ _ (u.1.trans d.1.symm) ((u.2 x).trans (d.2 x).symm) j
    exact Set.ext_iff.mp (eq_of_heq k) i
  · exact ⟨fun e => (cx ((hr.1 i).1 _ e)).elim,fun e => (cx ((hv.1 i).1 _ e)).elim⟩

end IU323
