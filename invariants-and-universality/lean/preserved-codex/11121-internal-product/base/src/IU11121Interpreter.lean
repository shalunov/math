import IU11121Extensional
/-! Formula recursion for an arbitrary ground relation, with an
interpretation theorem for the given generic. The recursion follows
CohenForcingDefinable16410, replacing reverse inclusion by actual
ordered-pair membership in the ground order graph. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}

def Belongs (V : ZFCModel.{0}) (E p x y : V.obj) :=
  ∃ b, Reads V E p b y ∧ Bisim V E p x b

theorem dBelongs (V : ZFCModel.{0}) (E p a b : ℕ) :
    V.D (fun s => Belongs V (s E) (s p) (s a) (s b)) := by
  unfold Belongs
  apply D.some
  exact (dReads V (E+1) (p+1) 0 (b+1)).both (dBisim V (E+1) (p+1) (a+1) 0)

def Interpret (V : ZFCModel.{0}) (P : V.obj) (s : Nat → V.obj) : Formula → V.obj → Prop
  | .eq i j,p => Bisim V P p (s i) (s j)
  | .mem i j,p => Belongs V P p (s i) (s j)
  | .bot,_ => False
  | .imp a b,p => ∀ q, V.atPair P q p → Interpret V P s a q →
      ∃ r, V.atPair P r q ∧ Interpret V P s b r
  | .all a,p => ∀ x q, V.atPair P q p →
      ∃ r, V.atPair P r q ∧ Interpret V P (push x s) a r

/-- A real first-order code is produced uniformly by recursion on the
very same input syntax, with arbitrary parameter positions. -/
theorem dInterpret (V : ZFCModel.{0}) (φ : Formula) (P p : Nat) (ι : Nat → Nat) :
    V.D (fun e => Interpret V (e P) (fun i => e (ι i)) φ (e p)) := by
  induction φ generalizing P p ι with
  | eq i j => exact dBisim V P p (ι i) (ι j)
  | mem i j => exact dBelongs V P p (ι i) (ι j)
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp a b ih jh =>
    change V.D (fun e => ∀ q, V.atPair (e P) q (e p) → Interpret V (e P)
      (fun i => e (ι i)) a q → ∃ r, V.atPair (e P) r q ∧ Interpret V (e P) (fun i => e (ι i)) b r)
    apply D.every
    apply D.imp (D.atPair V (P+1) 0 (p+1))
    apply D.imp (ih (P+1) 0 (fun i => ι i+1))
    apply D.some
    exact (D.atPair V (P+2) 0 1).both (jh (P+2) 0 (fun i => ι i+2))
  | all a ih =>
    change V.D (fun e => ∀ x q, V.atPair (e P) q (e p) →
      ∃ r, V.atPair (e P) r q ∧ Interpret V (e P) (push x fun i => e (ι i)) a r)
    apply D.every
    apply D.every
    apply D.imp (D.atPair V (P+2) 0 (p+2))
    apply D.some
    have ih' := ih (P+3) 0 (fun | 0 => 2 | i+1 => ι i+3)
    exact (D.atPair V (P+3) 0 1).both (ih'.congr (fun e => by
      have eq : (fun i => e ((fun | 0 => 2 | i+1 => ι i+3) i)) =
          push (e 2) (fun i => e (ι i+3)) := by
        funext i
        cases i <;> rfl
      rw [eq]))


variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)

theorem interpret_iff (φ : Formula) (s : ℕ → V.obj) {p : V.obj} (hp : R.valid p) :
    Interpret V A.edges s φ p ↔ Forces R s φ p := by
  induction φ generalizing s p with
  | eq => exact match_iff A hp
  | mem => exact exists_congr fun _ => and_congr (reads_iff A) (match_iff A hp)
  | bot => exact Iff.rfl
  | imp a b ih jh =>
    rw [Interpret,Forces]
    simp only [A.edge]
    exact forall_congr' fun q => imp_congr_right fun l =>
      imp_congr (ih s l.1) (exists_congr fun r => and_congr_right fun m => jh s m.1)
  | all a ih =>
    rw [Interpret,Forces]
    simp only [A.edge]
    exact forall_congr' fun x => forall_congr' fun q => imp_congr_right fun l =>
      exists_congr fun r => and_congr_right fun m => ih (push x s) m.1

theorem satisfaction (φ : Formula) (s : ℕ → V.obj) :
    φ.holds g.mem (g.name ∘ s) ↔ ∃ p ∈ G, Interpret V A.edges s φ p :=
  (g.truth s φ).trans (exists_congr fun p =>
    and_congr_right fun h => (interpret_iff A φ s (g.valid p h)).symm)

theorem product_entry {x y t : V.obj} (prod : V.Product x y t) (a b : V.obj) :
    V.atPair t a b ↔ V.mem a x ∧ V.mem b y := by
  refine (prod _).trans ⟨?_,fun h => ⟨_,_,h.1,h.2,rfl⟩⟩
  rintro ⟨u,v,hu,hv,eq⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact ⟨hu,hv⟩

theorem as_name (x : g.Domain) : ∃ t, g.name t = x :=
  Quotient.inductionOn x fun t => ⟨t,rfl⟩

theorem as_env (s : ℕ → g.Domain) : ∃ e, g.name ∘ e = s := by
  choose e he using fun i => as_name g (s i)
  exact ⟨e,funext he⟩

theorem on_push (x : V.obj) (s : ℕ → V.obj) :
    g.name ∘ push x s = push (g.name x) (g.name ∘ s) := by
  funext i
  cases i <;> rfl

include A in
theorem image (B : V.obj) : ∃ z : g.Domain, ∀ w, g.mem w z ↔ ∃ t, V.mem t B ∧ g.name t = w := by
  obtain ⟨T,hT⟩ := V.cartesian B A.carrier
  obtain ⟨p,hp⟩ := g.nonempty
  refine ⟨g.name T,fun w => (g.members _ _).trans ?_⟩
  constructor
  · rintro ⟨t,q,_,e,rfl⟩
    exact ⟨t,((product_entry hT _ _).mp e).1,rfl⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨t,p,hp,(product_entry hT _ _).mpr ⟨h,(A.valid _).mpr (g.valid _ hp)⟩,rfl⟩

end IU11121.Extension
