import YuSwaps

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

variable {F : N M → Real M → Real M} {r s : Γ → Real M} {t n : N M} {u v : Real M}

variable {R : Real M → Real M → Prop} {f : Real M → Real M}
def leastWord (F : N M → Real M → Real M) (x y : Real M) :=
  minim (fun i => atWord F i x = y)

theorem leastWord_code (dc : DC M) (a : Generators R F) (w : N M) :
    Coded (sq M) (fun p => w = leastWord F p.1 p.2) := by
  apply on_square (R:=fun x y => w = leastWord F x y)
  apply least_index dc (R:=fun i z => atWord F i (leftR M z) = rightR M z)
  · exact fun i z => equalD (actD a.defn i.hi i.lo ((left dc).defn z)) ((right dc).defn z)
  exact fun i => ((left dc).comp dc (act_map dc a.defn a.borel (hi i) (lo i))).equal dc (right dc)

theorem leastWord_spec (a : Generators R F) (h : R u v) :
    atWord F (leastWord F u v) u = v ∧ ∀ w, w < leastWord F u v → atWord F w u ≠ v := by
  obtain ⟨i,b⟩ := a.covers _ _ h
  apply min_spec (P:=fun j => atWord F j u = v)
    (fun j => equalD (actD a.defn j.hi j.lo (RV.const _)) (RV.const _))
  exact ⟨prepend i (cp 0 0),by rw [reads_prepend a.defn,atWord,lo_cp,hi_cp,act_zero a.defn,b]⟩

theorem orbit_stays (b : Coded (sq M) (fun p => R p.1 p.2))
    (tr : ∀ x y z, R x y → R y z → R x z) (a : Generators R F)
    (h : R u u) (w : N M) : R u (atWord F w u) := by
  apply D.ind (r:=fun n => R u (act F (hi w) n u)) _ _ _ (lo w)
  · exact joint_code b (Num.const 0) (RV.const _) (actD a.defn (Num.const _)
      (Num.norm (V.root M)) (RV.const _))
  · rwa [act_zero a.defn]
  intro n ih
  rw [act_succ a.defn]
  rcases a.edges (letter (hi w) n) (act F (hi w) n u) with e|e
  · rwa [e]
  exact tr _ _ _ ih e

theorem same_array_degree (a : Generators R F) (e : ∀ i x, F i (F i x) = x)
    (b : RealMap f) (h : R u v) : degree (array F f u) = degree (array F f v) := by
  obtain ⟨i,rfl⟩ := a.covers _ _ h
  apply (degree_eq _ _).mpr
  have k := reindex a.defn b (F i u) i
  rw [e i u] at k
  exact ⟨k,reindex a.defn b u i⟩

namespace Presentation
variable {L : Presentation M} {E P₀ : M.obj}

theorem CBER.symm (h : L.CBER E) (x y) (p : L.Related E x y) : L.Related E y x := by
  obtain ⟨a,b,s,t,v,w,m⟩ := p
  exact ⟨b,a,t,s,w,v,h.symmetric _ _ m⟩

theorem CBER.trans (h : L.CBER E) (x y z) (p : L.Related E x y) (q : L.Related E y z) :
    L.Related E x z := by
  obtain ⟨a,b,s,t,v,w,m⟩ := p
  obtain ⟨c,d,r,u,k,l,n⟩ := q
  obtain rfl := L.injective _ _ t r (w.trans k.symm)
  exact ⟨_,_,s,u,v,l,h.transitive _ _ _ m n⟩

theorem PositiveField.positive (h : L.PositiveField P₀) {a} (m : M.mem a L.X) :
    Positive (L.Section P₀ (L.name a)) := by
  intro b
  apply h.mass a m
  intro n
  obtain ⟨U,p,w⟩ := b n
  exact ⟨U,p,fun y e => w y ⟨a,m,rfl,e⟩⟩

theorem CBER.orbit (dc : DC M) (h : L.CBER E) (b : RealMap f) :
    ∃ F, Generators (L.Related E) F ∧ (∀ i x, F i (F i x) = x) ∧
      (∀ i, Coded (sq M) (fun p => i = leastWord F p.1 p.2)) ∧
      (∀ a, M.mem a L.X → ∀ y, L.Related E (L.name a) y ↔ ∃ w, atWord F w (L.name a) = y) ∧
      RealMap (array F f) ∧ (∀ x, TLe (f x) (array F f x)) ∧
      ∀ x y, L.Related E x y → degree (array F f x) = degree (array F f y) := by
  obtain ⟨G,v⟩ := generators dc h.borel h.countable
  obtain ⟨t,e⟩ := all_swaps dc v h.symm
  refine ⟨_,t,e,leastWord_code dc t,?_,array_map dc t.defn t.borel b,
    identity_row t.defn b,fun _ _ => same_array_degree t e b⟩
  intro a m y
  refine ⟨fun p => ⟨_,(leastWord_spec t p).1⟩,?_⟩
  rintro ⟨w,rfl⟩
  exact orbit_stays h.borel h.trans t ⟨a,a,m,m,rfl,rfl,h.reflexive _ m⟩ w
end Presentation

end IU8114.Transport
