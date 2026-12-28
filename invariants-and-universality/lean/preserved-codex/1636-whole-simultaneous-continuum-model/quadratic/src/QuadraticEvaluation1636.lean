import QuadraticTheory1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}

namespace Free
variable {A' : Free P}

theorem transport (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (c : A'.Subst Q γ α r)
    (w : V.Map v V.omega Q.X) (e : ∀ i, V.mem i V.omega → V.ev v i = α i)
    (q : Equations.Valid V L n p)
    (b : Equations.Reads V L P.X P.O (command P A'.mul) A'.canonical t n p) :
    ∃ W, Equations.Reads V L Q.X Q.O (command Q γ) v W n p ∧
      ∀ i, V.mem i n → V.ev W i = V.ev r (V.ev t i) := by
  obtain ⟨W,m,k⟩ := V.func n Q.X (fun i => V.ev r (V.ev t i)) (by cells1634)
    (fun _ i => c.lin.into (ev_mem b.1 i))
  have a (i) (h : V.mem i V.omega) : V.mem (α i) Q.X := (e _ h) ▸ ev_mem w h
  refine ⟨_,⟨m,?_⟩,k⟩
  intro i h
  rw [k _ h]
  rcases b.2 i h with ⟨s,z⟩|⟨j,y,s,z⟩|⟨l,x,y,m,j,f,s,z⟩
  · exact .inl ⟨s,by rw [z,c.lin.zero]⟩
  · exact .inr (.inl ⟨j,y,s,by rw [z,A'.canonical_eq y,c.vars y,e _ y]⟩)
  have x' := V.omega_ord.2.1 _ q.1 _ h _ j
  have y' := V.omega_ord.2.1 _ q.1 _ h _ f
  exact .inr (.inr ⟨l,x,y,m,j,f,s,by rw [z,k _ x',k _ y',
    c.command u d a m (ev_mem b.1 x') (ev_mem b.1 y')]⟩)

def Models (P : Space s) (L E : V.obj) (γ : V.obj → V.obj → V.obj) :=
  Equations.Satisfies V L E P.X P.O (command P γ)

theorem apply_diff (a : Linear P Q α) (h : V.mem x P.X) (k : V.mem y P.X) :
    α (diff P x y) = Q.O ↔ α x = α y := by
  rw [diff,a.add h (P.smul (minus_mem s) k),a.smul (minus_mem s) k]
  exact diff_zero _ (a.into h) (a.into k)

theorem eval_zero (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (t : Models Q L E γ) (p : A'.Relator L E x)
    (c : A'.Subst Q γ α r) (j : InternalFn V α)
    (h : ∀ i, V.mem i V.omega → V.mem (α i) Q.X) : V.ev r x = Q.O := by
  obtain ⟨n,l,i,k,T,y,q,a,b,w,rfl⟩ := p
  obtain ⟨v,m,e⟩ := V.func V.omega Q.X α (j (DF.input _)) h
  obtain ⟨W,g,z⟩ := transport u d c m e q w
  apply (apply_diff c.lin (ev_mem w.1 a) (ev_mem w.1 b)).mpr
  rw [←z _ a,←z _ b,t _ _ _ _ y q a b _ _ m g]

theorem of_zero (A' : Free P) (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (h : ∀ x, A'.Relator L E x → ∀ v, V.Map v V.omega Q.X →
      ∀ r, A'.Subst Q γ (V.ev v) r → V.ev r x = Q.O) : Models Q L E γ := by
  intro n p i j a q t k v R m e
  obtain ⟨T,b⟩ := Equations.total (cmdDF A'.rows.df P) P.zero (cmd_closed A'.rows.toBilinear u)
    A'.canonical_map q
  obtain ⟨r,c⟩ := A'.subst_exists d (α:=V.ev v) (fun z => (DF.const _ _).ev z) (fun _ z => ev_mem m z)
  obtain ⟨W,g,z⟩ := transport u d c m (fun _ _ => rfl) q b
  obtain rfl := Equations.unique q e g
  rw [z _ t,z _ k]
  exact (apply_diff c.lin (ev_mem b.1 t) (ev_mem b.1 k)).mp
    (h _ ⟨_,_,_,_,_,a,q,t,k,b,rfl⟩ _ m _ c)
end Free

end Quadratic
end Interval
end IU1636.Relative
