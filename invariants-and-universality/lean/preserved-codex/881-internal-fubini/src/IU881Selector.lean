import IU881Numeric
/-! One selector output stores all requested precisions for the
complement of a horizontal section. The coding is by actual array rows. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def bank (M : Model.{u}) (G : M.obj) :=
  tape (fun j => bit (view M (read M G (lo j).v)) (hi j))

theorem bank_row (M : Model.{u}) (G : M.obj) (i : N M) :
    row M (bank M G) i = view M (read M G i.v) := by
  have q : Inside (fun j : N M => bit (view M (read M G (lo j).v)) (hi j)) :=
    graph_exists (bitV (RV.view ((V.const _).rd (Num.norm (V.root _)).lo.v))
      (Num.norm (V.root _)).hi)
  apply Real.by_bit; intro t
  have a : bit (row M (bank M G) i) t = bit (bank M G) (cp i t) := by
    unfold bit; rw [row_spec]
  rw [a,bank,q.bit_tape,lo_cp,hi_cp,bit_bool]

variable {p : Real M → Real M → Prop}

def valid (p : Real M → Real M → Prop) (x c : Real M) :=
  ∀ k, budget M (unpack (row M c k)) k ∧
    ∀ y : Real M, ¬ p x y → ∃ l, hit M (unpack (row M c k)) y.v l

theorem validD (d : binaryD p) (a : RV A r) (b : RV A s) :
    D A (fun t => valid p (r t) (s t)) := by
  apply D.allN
  have k := Num.norm (V.last A)
  have w := unpackV (rowV b.up k)
  apply D.and (budgetD w k)
  apply allR; apply D.imp (d a.up.up (RV.view (V.last _))).neg; apply D.exN
  exact hitD w.up.up (RV.view (V.last _)).up.v (Num.norm (V.last _))

theorem valid_exists (ad : AD M) (d : binaryD p) (x : Real M) (h : Fair M (p x)) :
    ∃ c, valid p x c := by
  let q := fun k c => budget M (unpack c) k ∧
    ∀ y : Real M, ¬ p x y → ∃ l, hit M (unpack c) y.v l
  have v : dataD q := by
    intro Γ A i r u a
    apply D.and (budgetD (unpackV a) u)
    apply allR; apply D.imp (d (RV.const x) (RV.view (V.last _))).neg; apply D.exN
    exact hitD (unpackV a.up.up) (RV.view (V.last _)).up.v (Num.norm (V.last _))
  have e (k) : ∃ c, q k c := by
    obtain ⟨O,b,g⟩ := h k
    refine ⟨token M O,(coded_budget _ _).mpr b,fun y hy => ?_⟩
    obtain ⟨l,u⟩ := g y hy
    exact ⟨l,(coded_hit _ _ _).mpr u⟩
  obtain ⟨G,g⟩ := choose_reals ad v e
  exact ⟨bank M G,fun k => by rw [bank_row]; exact g k⟩

def requested (M : Model.{u}) (p : Real M → Real M → Prop) :=
  cut M (twoTapes M) fun t => valid p (view M (first M t)) (view M (second M t))

theorem requested_at (d : binaryD p) (x c : Real M) :
    IU821FO.Rel (requested M p) x c ↔ valid p x c := by
  unfold IU821FO.Rel requested
  rw [mem_cut _ (validD d (RV.view (firstV (V.root _))) (RV.view (secondV (V.root _)))),
    fst_pair,snd_pair,view_eq,view_eq,and_iff_right (show M.mem (M.ordered x.v c.v)
      (twoTapes M) from in_cross ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr c.sub))]

theorem selector_pieces (ad : AD M) (d : binaryD p) (h : ∀ x, Fair M (p x)) :
    ∃ G, (∀ i, IU821FO.Works (M:=M) (requested M p) (IU821FO.entry M G i)) ∧
      Fair M fun x => ¬ IU821FO.Residual M G x := by
  have t : IU821FO.Total M (requested M p) := by
    intro x
    obtain ⟨c,v⟩ := valid_exists ad d x (h x)
    exact ⟨c,(requested_at d _ _).mpr v⟩
  obtain ⟨G,g⟩ := IU821FO.best_pieces ad (requested M p)
  exact ⟨G,fun i => (g i).1,thin_to_fair (IU821FO.thin_residual ad t g)⟩

end IU881.Freeze
