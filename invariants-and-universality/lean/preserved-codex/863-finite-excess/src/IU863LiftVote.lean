import IU863Vote
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Vote
open Masking Prefix
variable {h m T n k i j : N M} {W U₀ P L : M.obj} {U a r s : Real M}

def Live (P : M.obj) (U : Real M) (k h : N M) :=
  ∀ a b, Rel P a b →
    Domain U k a ∧ Domain U k b ∧ Many h (fun j => Rel P (move j a) (move j b))
def Dies (U : Real M) (k h : N M) (a : Real M) :=
  ¬ ∃ P, Live P U k h ∧ Rel P a (mask a)

theorem planD (v : RV A x) (w : RV A y) (p : RV A z) {i : Γ → N M} (t : Num A i) :
    D A (fun a => Plan (x a) (y a) (z a) (i a)) := by
  apply D.allN; apply D.allN
  let n := (Num.norm (V.last A)).up
  let l := (n.add n).cp (Num.norm (V.last A.up))
  exact ((bitD (leftD v).up.up l).bx (bitD (leftD w).up.up l)).eq
    (bitD p.up.up (t.up.up.add n))

def Holds (M : Model.{u}) (W P : M.obj) (z : M.obj) :=
  ∃ (a b r s c : Real M) (t u q : N M),
    z = key r s t u c q ∧ Rel P a b ∧ At W a r t ∧ At W b s u ∧ Plan a b c q

theorem holdsD (M : Model.{u}) (W P : M.obj) : D (base M) (Holds M W P) := by
  unfold Holds key At mark
  repeat' first | with_reducible apply planD | jl1

theorem lift (W P : M.obj) : ∃ L, ∀ r s t u c q,
    Entry L r s t u c q ↔
      ∃ a b, Rel P a b ∧ At W a r t ∧ At W b s u ∧ Plan a b c q := by
  let Y := M.power M.omega
  let Z := M.sUnion (M.pair Y M.omega)
  let B := M.power (M.power Z)
  have sub (r : Real M) : M.mem r.v Z :=
    (M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inl rfl),(M.power_spec _ _).mpr r.sub⟩
  have num (i : N M) : M.mem i.v Z :=
    (M.union_spec _ _).mpr ⟨M.omega,(M.pair_spec _ _ _).mpr (.inr rfl),i.ok⟩
  obtain ⟨L,g⟩ := sep (M.power (M.power B)) (holdsD M W P)
  refine ⟨L,fun r s t u c q => ⟨fun x => ?_,fun y => ?_⟩⟩
  · obtain ⟨a,b,r',s',c',t',u',q',e,y⟩ := ((g _).mp x).2
    obtain ⟨w,v⟩ := op_inj (M:=M) e
    obtain ⟨p,z⟩ := op_inj (M:=M) w
    obtain ⟨i,l⟩ := op_inj (M:=M) v
    obtain ⟨d,f⟩ := cp_inj (N.ext l)
    obtain ⟨j,k⟩ := cp_inj f
    rw [Real.ext p,Real.ext z,Real.ext i,d,j,k]
    exact ⟨a,b,y⟩
  · obtain ⟨a,b,y⟩ := y
    exact (g _).mpr ⟨IU863.pair_bound (M:=M) (IU863.pair_bound (M:=M) (sub r) (sub s))
      (IU863.pair_bound (M:=M) (sub c) (num _)),a,b,r,s,c,t,u,q,rfl,y⟩

theorem coherent_of_live (d : Run W U k (ev h) T m) (v : Live P U k h)
    (l : ∀ r s t u c q, Entry L r s t u c q ↔
      ∃ a b, Rel P a b ∧ At W a r t ∧ At W b s u ∧ Plan a b c q) :
    Coherent h T m L := by
  intro r s t u c q z
  obtain ⟨a,b,w,x,y,f⟩ := (l _ _ _ _ _ _).mp z
  obtain ⟨p,j,t'⟩ := v a b w
  obtain ⟨e,g⟩ := d _ _ _ p x
  obtain ⟨i,b'⟩ := d _ _ _ j y
  refine ⟨by rw [e,i]; exact f.bit, t'.map (fun o t' u' => ?_)⟩
  obtain ⟨p',j',_⟩ := v _ _ u'
  obtain ⟨r',a',_,e'⟩ := g o t' p'
  obtain ⟨s',s'',_,c'⟩ := b' o t' j'
  exact ⟨r',s',e',c',(l _ _ _ _ _ _).mpr ⟨_,_,u',a',s'',f.next o⟩⟩

theorem live_payload (d : Run W U k (ev h) T m) (e : ¬Dies U k h a)
    (b : At W a r i) (c : At W (mask a) s j) :
    Payload h T m r s i j (right a) := by
  obtain ⟨P,v,w⟩ := not_not.mp e
  obtain ⟨L,l⟩ := lift W P
  exact ⟨L,coherent_of_live d v l,(l _ _ _ _ _ _).mpr ⟨_,_,w,b,c,plan_mask a⟩⟩

/-- A purely finite-table program obstruction. The unique output
is specified by all its bits, including nonstandard positions. -/
def Uncomputed (M : Model.{u}) (h T m : N M) :=
  ∃ (r s c : Real M) (i j : N M), degree r = degree s ∧
    Payload h T m r s i j c ∧ (∀ v, Payload h T m r s i j v → v = c) ∧
      ¬ TLe c (join r s)

theorem split_loss (d : Run W U k (ev h) T m)
    (v : ¬Thin (Lost W U k) (S (S (S 0)))) :
    (¬Thin (Dies U k h) (S (S (S 0)))) ∨ Uncomputed M h T m := by
  apply or_iff_not_imp_right.mpr
  intro e s
  apply v
  apply s.sub
  rintro a ⟨_,_,r,t,i,j,b,c,y,l⟩
  apply Classical.byContradiction
  intro f
  have z := live_payload d f b c
  exact e ⟨r,t,_,i,j,y,z,fun _ g => unique g z,l⟩

def Barrier (M : Model.{u}) (h k : N M) :=
  (∃ U : Real M, Bound U (S (S (S (S k)))) ∧
    ¬Thin (Dies U (S (S (S (S k)))) h) (S (S (S 0)))) ∨
  (∃ T m, Uncomputed M h T m)

theorem split_tables (p : FailingTables M W) (h k : N M) : Barrier M h k := by
  obtain ⟨U,T,m,u,v,w⟩ := p (ev h) k
  exact (split_loss v w).imp (fun d => ⟨U,u,d⟩) (fun d => ⟨T,m,d⟩)
end Vote

theorem split_undecoded (M : Model.{u}) (ad : AD M)
    {n : N M} {G : M.obj} {C E : Real M} (v : Undecoded M n G C E) :
    ∀ h k : N M, Vote.Barrier M h k := by
  obtain ⟨_,_,p⟩ := Masking.failing_tables ad v
  exact Vote.split_tables p

/-- Partial consequence only. Both alternatives are independent of the
degree-map F and of the Borel list. The field itself retains the given
fiber constraint and the same parameter c throughout the reduction. -/
theorem split_counterexample (M : Model.{u}) (bad : ¬IU863.Printed M) :
    AD M ∧ (∀ h k : N M, Vote.Barrier M h k) ∧
      ∃ f : Real M → M.obj, DMap f ∧ DegreeValued f ∧ Push f ∧
        ∀ w : Real M, ∃ (b c : Real M) (W : M.obj),
          TLe w b ∧ (∀ x, TLe b x → Failure f x) ∧
          Masking.Constrained f W b c ∧ Masking.FailingTables M W := by
  obtain ⟨ad,f,hf,ht,hp,u⟩ := cofinal_tables M bad
  obtain ⟨_,_,_,_,_,_,v⟩ := u ⟨M.empty,fun _ h => (M.empty_spec _ h).elim⟩
  exact ⟨ad,Vote.split_tables v,f,hf,ht,hp,u⟩

end IU863.Labels
end
