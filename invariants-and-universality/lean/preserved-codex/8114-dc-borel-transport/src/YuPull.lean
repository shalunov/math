import YuRandomCode

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {T : Chart M} {K : Basis T} {g : M.obj → T.X}
structure ReadsChart (B : Basis C) (K : Basis T) (g : M.obj → T.X) : Prop where
  raw : ∀ {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj}, V A a →
    V A (fun z => T.addr (g (a z)))
  balls : ∀ (p : T.X) (n : N M), Visible B (fun z => T.near p (g z) n)

theorem ReadsChart.cyl (dc : DC M) (d : ReadsChart B K g) (i : N M) :
    Visible B (fun z => CylTest K (T.addr (g z)) i) := by
  by_cases p : ∃ t, CylTest K (T.addr t) i
  · obtain ⟨t,q,h⟩ := p
    apply (d.balls t (lo (pred i))).congr
    intro z
    rw [K.near,h,CylTest,and_iff_right q,eq_comm]
  exact (fixed dc B False).congr fun z => iff_false_intro (fun h => p ⟨g z,h⟩)

theorem ReadsChart.opens (dc : DC M) (d : ReadsChart B K g)
    {E : M.obj} (o : T.IsOpen (T.test E)) :
    Visible B (fun z => M.mem (T.addr (g z)) E) := by
  let R := fun i z => good K E i ∧ CylTest K (T.addr (g z)) i
  have defn : FamilyD R := fun i a => (goodD K (V.const _) i).and (cylTestD K (d.raw a) i)
  apply (someN dc defn (fun i => (fixed dc B _).both (d.cyl dc i))).congr
  intro z
  constructor
  · intro h
    obtain ⟨n,p⟩ := o (g z) h
    obtain ⟨i,q⟩ := cylinder_basis K (g z) n
    exact ⟨i,test_norm K (P:=fun a => CylTest K a i → M.mem a E)
      (fun r t => p r ((q _).mp t)),(q _).mpr ((K.near _ _ _).mpr rfl)⟩
  rintro ⟨i,h,v⟩
  have e := h (T.addr (g z))
  rw [K.fix] at e
  exact e v

theorem ReadsChart.pull (dc : DC M) (d : ReadsChart B K g)
    {R : T.X → Prop} (h : T.Borel R) : Visible B (fun z => R (g z)) := by
  let Q := fun E => ∃ r : Real M, Well r ∧ ∀ a,
    M.mem (T.addr (g (B.norm a))) E ↔ eval B r (B.norm a)
  have u : D (base M) Q := by
    apply D.exR
    apply D.and (wellD (RV.view (V.last _)))
    apply D.all
    let a := B.normD (V.last (base M).up)
    exact ((d.raw a).mem (V.root M).up.up).iff (IU8111DC.evalD B (RV.view (V.last _)).up a)
  obtain ⟨S,m⟩ := sep (M.power T.box) u
  have e (E) : M.mem E S ↔ M.sub E T.box ∧ Visible B (fun z => M.mem (T.addr (g z)) E) := by
    rw [m,M.power_spec]
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨r,b,q⟩
      exact ⟨r,b,fun x => by simpa only [B.fix] using q (C.addr x)⟩
    rintro ⟨r,b,q⟩
    exact ⟨r,b,test_norm B (P:=fun z => M.mem (T.addr (g z)) E ↔ eval B r z) q⟩
  have fetch (E) (p : T.Has S E) := ((e E).mp p.2).2
  have σ : T.Sigma S := by
    constructor
    · exact fun E v o => (e E).mpr ⟨v,d.opens dc o⟩
    · exact fun E t H v p => (e H).mpr ⟨v,(fetch E t).neg.congr fun z => p (g z)⟩
    · exact fun E H t u L v p => (e L).mpr ⟨v,((fetch E t).both (fetch H u)).congr fun z => p (g z)⟩
    intro G t E v p
    let P := fun (i : N M) z => M.mem (T.addr (g z)) (read M G i.v)
    have dp : FamilyD P := fun i a => (d.raw a).mem ((V.const G).rd i.v)
    exact (e E).mpr ⟨v,(someN dc dp (fun i => fetch _ (t i))).congr fun z => p (g z)⟩
  obtain ⟨E,t,p⟩ := h S σ
  exact (fetch E t).congr fun z => (p (g z)).symm

theorem TapeMap.asChart (dc : DC M) (u : TapeMap B x) :
    ReadsChart B (cant M) x :=
  ⟨fun a => (u.defn a).v,fun t n => (constant dc B t).agree dc u n⟩

theorem TapeMap.paired (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) :
    ReadsChart B (sq M) (fun z => (x z,y z)) :=
  ⟨fun a => (u.defn a).v.ord (v.defn a).v,
    fun t n => ((constant dc B t.1).agree dc u n).both ((constant dc B t.2).agree dc v n)⟩

def RealMap (f : Real M → Real M) :=
  Field (fun r => (f r).v) ∧ ∀ i, Coded (cant M) (fun r => bit (f r) i = 1)

theorem TapeMap.comp (dc : DC M) (u : TapeMap B x)
    {f : Real M → Real M} (h : RealMap f) : TapeMap B (fun z => f (x z)) :=
  ⟨fun a => h.1.graph (u.defn a),fun i => (u.asChart dc).pull dc (to_borel _ (h.2 i))⟩

theorem RealMap.graph (dc : DC M) {f : Real M → Real M} (h : RealMap f) :
    HasEvaluation (sq M) (fun p => f p.1 = p.2) := by
  apply (coded_iff_evaluation _ _).mp
  exact on_square (R:=fun a b => f a = b) (((left dc).comp dc h).equal dc (right dc))

theorem RealMap.codebook (dc : DC M) {f : Real M → Real M} (h : RealMap f) :
    ∃ G H : M.obj, ExactSeq M H ∧ ∀ i : N M,
      Well (entry M G i) ∧ Evaluation (cant M) (entry M G i) (read M H i.v) ∧
      ∀ r : Real M, bit (f r) i = 1 ↔ eval (cant M) (entry M G i) r.v := by
  let P := fun (i : N M) (z : M.obj) => bit (f (view M z)) i = 1
  have d : FamilyD P := by
    intro Γ A _ a i v
    have q : RV A (fun z => f (view M (a z))) := h.1.graph (RV.view v)
    exact (bitD q i).eq (Num.const 1)
  have t (i) : Visible (cant M) (P i) := ((input dc).comp dc h).coord i
  obtain ⟨G,H,u,w⟩ := choose_codes (cant M) dc d t
  refine ⟨G,H,u,fun i => ⟨(w i).1.1,(w i).2,fun r => ?_⟩⟩
  have q := (w i).1.2 ((cantor M).addr r)
  rw [(cant M).fix] at q
  change bit (f (view M r.v)) i = 1 ↔ eval (cant M) (entry M G i) r.v at q
  rwa [view_eq] at q

end IU8114.Transport
