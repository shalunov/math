import YuChart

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

open Finite Computes

theorem from_table {X : Real M} {p : Fn M} {e : N M} (h : Implements X e p) :
    Computes (bit X) p := by
  let T (i t : N M) := Verified X (lo t) ∧ Row (lo t) e i (hi t)
  have d : Check (bit X) (fun i => T (lo i) (hi i)) :=
    (verifiedPC X ident.right.left).both (rowPC ident.right.left (kon e) ident.left ident.right.right)
  have g (i : N M) : Machine.Smallest (T i) (minim (T i)) := by
    apply min_spec (testRow (T:=T) d i)
    obtain ⟨s,z,l⟩ := h.gives i
    exact ⟨cp s (p i),by simp only [T,lo_cp,hi_cp,z,l,and_self]⟩
  have q : Computes (bit X) (fun i => minim (T i)) := by
    apply Computes.search d
    intro i
    simp only [lo_cp,hi_cp,zero_test]
    exact ⟨(g i).1,fun j l m => (g i).2 j l (zero_test.mp m)⟩
  exact q.right.cong fun i => ((h _ _).mp ⟨_,(g i).1⟩).symm

theorem numerical_iff (x y : Real M) :
    TLe y x ↔ ∃ e, Implements x e (bit y) :=
  ⟨Finite.compile,fun ⟨_,t⟩ => from_table t⟩

def number (h r : Real M) := minim (fun e => Implements h e (bit r))

theorem number_exact {h r : Real M} (d : TLe r h) :
    Program.readout h (number h r) = r :=
  Program.readout_exact (min_spec (P:=fun e => Implements h e (bit r))
    (fun i => Program.implementsD (RV.const _) i (RV.const _)) (Finite.compile d)).1

theorem numberD {x y : Γ → Real M} (h : RV A x) (r : RV A y) :
    Num A (fun z => number (x z) (y z)) :=
  minD (P:=fun z e => Implements (x z) e (bit (y z)))
    (Program.implementsD h.up (Num.norm (V.last _)) r.up)

theorem countable_below (h : Real M) :
    ∃ G : M.obj, (∀ z, M.mem z G ↔ ∃ r : Real M,
      z = M.ordered r.v (number h r).v) ∧
      ∀ r : Real M, TLe r h → Program.readout h (asN M (read M G r.v)) = r := by
  let r := RV.view (V.root M)
  obtain ⟨G,w⟩ := replace (M.power M.omega) ((V.root M).ord (numberD (RV.const h) r).v)
  have t (z) : M.mem z G ↔ ∃ a : Real M, z = M.ordered a.v (number h a).v := by
    rw [w]
    constructor
    · rintro ⟨v,m,rfl⟩
      let b : Real M := ⟨v,(M.power_spec _ _).mp m⟩
      exact ⟨b,by change M.ordered b.v (number h (view M b.v)).v = _; rw [view_eq]⟩
    rintro ⟨a,rfl⟩
    exact ⟨a.v,(M.power_spec _ _).mpr a.sub,by rw [view_eq]⟩
  refine ⟨G,t,fun a d => ?_⟩
  have e : read M G a.v = (number h a).v := by
    apply pick_spec (p:=M.atPair G a.v) ((t _).mpr ⟨a,rfl⟩)
    intro u m
    obtain ⟨b,v⟩ := (t _).mp m
    obtain ⟨l,k⟩ := op_inj (M:=M) v
    rw [Real.ext l]; exact k
  rw [e,asN_v]; exact number_exact d

theorem countable_class (h : Real M) {P : Real M → Prop}
    (d : ∀ r, P r → degree h = degree r) : AtMostCountable M P := by
  obtain ⟨G,_,v⟩ := countable_below h
  have t r p := v r ((degree_eq _ _).mp (d r p)).2
  exact ⟨G,fun r s a b e => (t r a).symm.trans ((congrArg (Program.readout h) e).trans (t s b))⟩

theorem certificate_local {r s : Real M} {t : N M} (v : Agree r s (lo t)) :
    Verified r t → Verified s t := by
  intro b e n y m
  have h := b _ _ _ m
  have a := v n (range_row m).2.1
  unfold Rule at h ⊢
  rwa [← a]

theorem bit_eq (r s : Real M) (i : N M) :
    bit r i = bit s i ↔ (bit r i = 1 ↔ bit s i = 1) := by
  constructor
  · intro e; rw [e]
  intro e
  rw [bit_one,bit_one] at e
  simp only [bit,e]

theorem TapeMap.same (u : TapeMap B x) (v : TapeMap B y) (n : N M) :
    Visible B (fun z => bit (x z) n = bit (y z) n) :=
  ((u.coord n).iff (v.coord n)).congr fun _ => bit_eq _ _ _

theorem constant (dc : DC M) (B : Basis C) (r : Real M) : TapeMap B (fun _ => r) :=
  ⟨fun _ => RV.const _,fun _ => fixed dc B _⟩

theorem TapeMap.eq_num (dc : DC M) (u : TapeMap B x) (i n : N M) :
    Visible B (fun z => bit (x z) i = n) := by
  apply (((u.coord i).both (fixed dc B ((1:N M) = n))).either
    ((u.coord i).neg.both (fixed dc B ((0:N M) = n)))).congr
  intro z
  rw [bit_one]
  by_cases e : M.mem i.v (x z).v <;> simp [bit,e]

theorem TapeMap.agree (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) (n : N M) :
    Visible B (fun z => Agree (x z) (y z) n) := by
  apply everyN dc (R:=fun i z => i < n → bit (x z) i = bit (y z) i)
  · exact fun i a => (i.lt (Num.const n)).imp ((bitD (u.defn a) i).eq (bitD (v.defn a) i))
  exact fun i => (fixed dc B _).imp (u.same v i)

theorem TapeMap.equal (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) :
    Visible B (fun z => x z = y z) := by
  apply (everyN dc (R:=fun i z => bit (x z) i = bit (y z) i)
    (fun i a => (bitD (u.defn a) i).eq (bitD (v.defn a) i)) (u.same v)).congr
  exact fun _ => ⟨fun e => by rw [e]; exact fun _ => rfl,Real.by_bit⟩

end IU8114.Transport
