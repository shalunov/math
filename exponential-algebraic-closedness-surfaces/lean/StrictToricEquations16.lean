module
public import StrictToricAtlas16
public import StrictIncidenceRays14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Toric16
variable {n:ℕ} {W V : Set (Point n)} {R : Point n→Prop}

def hull (Z:Set (Vec n)) := {u:Vec n|∀ f,Poly f→(∀x∈Z,f x=0)→f u=0}
theorem to_hull {Z:Set (Vec n)} : Z⊆hull Z:=fun _ h _ _ vanish=>vanish _ h
theorem hull_closed (Z:Set (Vec n)):IsClosed (hull Z):=by
  let F:={f:Vec n→ℂ//Poly f ∧ ∀v∈Z,f v=0}
  have eq:hull Z=⋂f:F,{v|f.1 v=0}:=by
    ext z;simp only [hull,mem_ofPred_eq,mem_iInter];constructor
    · intro h f;exact h _ f.2.1 f.2.2
    intro h f p van;exact h ⟨f,p,van⟩
  rw [eq];apply isClosed_iInter;intro f
  obtain ⟨P,e⟩:=as_polynomial f.2.1
  apply isClosed_eq _ continuous_const
  rw [funext e];exact continuous_iff_continuousAt.mpr fun x=>(StrictCone.polynomial_analytic P x).continuousAt

/-- A rational representative valid on the full (nonzero) complex torus,
whose denominator is certified nonzero there. -/
def Fraction (f:Vec n→ℂ):Prop:=∃a b:Vec n→ℂ,Poly a ∧ Poly b ∧
    ∀u,Torus u→b u≠0 ∧ f u*b u=a u
theorem Fraction.of_poly {f:Vec n→ℂ} (hf:Poly f):Fraction f :=
  ⟨f,fun _=>1,hf,.c 1,fun _ _=>⟨one_ne_zero,mul_one _⟩⟩
theorem Fraction.add {f g:Vec n→ℂ} (F:Fraction f) (G:Fraction g):Fraction (fun u=>f u+g u) := by
  obtain ⟨a,b,ha,hb,h⟩:=F;obtain ⟨c,d,hc,hd,i⟩:=G
  refine ⟨fun u=>a u*d u+c u*b u,fun u=>b u*d u,(ha.mul hd).add (hc.mul hb),hb.mul hd,fun u hu=>?_⟩
  obtain ⟨n,e⟩:=h _ hu;obtain ⟨m,k⟩:=i _ hu;exact ⟨mul_ne_zero n m,by dsimp only;rw [←e,←k];ring⟩
theorem Fraction.mul {f g:Vec n→ℂ} (F:Fraction f) (G:Fraction g):Fraction (fun u=>f u*g u) := by
  obtain ⟨a,b,ha,hb,h⟩:=F;obtain ⟨c,d,hc,hd,i⟩:=G
  refine ⟨fun u=>a u*c u,fun u=>b u*d u,ha.mul hc,hb.mul hd,fun u hu=>?_⟩
  obtain ⟨n,e⟩:=h _ hu;obtain ⟨m,k⟩:=i _ hu;exact ⟨mul_ne_zero n m,by dsimp only;rw [←e,←k];ring⟩
theorem flip_fraction (s:Fin n→Bool) {f:Vec n→ℂ} (hf:Poly f): Fraction (f∘flip s) := by
  induction hf with
  | c z=>exact Fraction.of_poly (.c z)
  | x i=>cases e:s i with
         | false=>simpa only [Function.comp_def,flip,e,if_false,Bool.false_eq_true] using (Fraction.of_poly (.x i))
         | true=>exact ⟨fun _=>1,fun u=>u i,.c 1,.x i,fun u hu=>⟨hu i,by simp [Function.comp_def,flip,e,hu i]⟩⟩
  | add _ _ h g=>exact h.add g
  | mul _ _ h g=>exact h.mul g

def locus (W:Set (Point n)) (s:Fin n→Bool) : Set (Vec n) := flip s '' (Prod.snd '' W)
def chartVar (W:Set (Point n)) (s:Fin n→Bool) := hull (locus W s)

theorem torus_locus (wc:ClosedG W) (s:Fin n→Bool) {u} (h:u∈locus W s):Torus u := by
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩:=h;exact flip_torus s (wc.1 _ hw)

theorem actual_trace (fiber:FiberModel V R W) (s:Fin n→Bool) {u:Vec n}
    (ht:Torus u) : u∈chartVar W s ↔ u∈locus W s := by
  classical
  refine ⟨?_,fun h=>to_hull h⟩
  intro hu
  obtain ⟨a,fix⟩:=fiber.fixed
  have hW:(a,flip s u)∈W:=by
    apply fiber.closed.2 _ (flip_torus s ht)
    intro f pf van
    let g:Vec n→ℂ:=fun y=>f (Sum.elim a y)
    have pg:Poly g:=pf.comp (fun y=>Sum.elim a y) (fun i=>by cases i with | inl i=>exact .c _ | inr k=>exact .x _)
    obtain ⟨P,D,pp,pd,rat⟩:=flip_fraction s pg
    have va:∀y∈locus W s,P y=0:=by
      rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rw [←(rat _ (flip_torus s (fiber.closed.1 _ hw))).2]
      change g (flip s (flip s w.2))*_=0;rw [flip_twice]
      have e:g w.2=f (coords w):=by unfold g coords;rw [fix w hw]
      rw [e,van w hw,zero_mul]
    exact (mul_eq_zero.mp ((rat _ ht).2.trans (hu _ pp va))).resolve_right (rat _ ht).1
  exact ⟨_,⟨_,hW,rfl⟩,flip_twice s u⟩

theorem chart_prime (fiber:FiberModel V R W) (s:Fin n→Bool) : ClosedPrime (chartVar W s) := by
  classical
  obtain ⟨w,hw⟩:=fiber.irred.1
  refine ⟨⟨_,to_hull (show flip s w.2∈locus W s from ⟨_,⟨w,hw,rfl⟩,rfl⟩)⟩,?_,?_⟩
  · intro u h f fp van;exact h f fp (fun x hx=>hx f fp van)
  intro f g pf pg vanished
  obtain ⟨A,B,pa,pb,ra⟩:=flip_fraction s pf
  obtain ⟨C,D,pc,pd,rc⟩:=flip_fraction s pg
  let snd:=fun p:Coord n→ℂ=>p∘Sum.inr
  have pA:Poly (A∘snd):=pa.comp snd (fun i=>.x (Sum.inr i))
  have pC:Poly (C∘snd):=pc.comp snd (fun i=>.x (Sum.inr i))
  obtain l|r:=fiber.irred.2 _ _ pA pC (by
    intro x hx;change A x.2*C x.2=0
    have tor:=fiber.closed.1 _ hx
    rw [←(ra _ tor).2,←(rc _ tor).2]
    have z:=vanished (flip s x.2) (to_hull ⟨_,⟨x,hx,rfl⟩,rfl⟩)
    change f (flip s x.2)*_* (g (flip s x.2)*_)=0
    linear_combination B x.2*D x.2*z)
  · left;intro x hx;apply hx _ pf;rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have h:=ra _ (fiber.closed.1 _ hu);exact (mul_eq_zero.mp (h.2.trans (l _ hu))).resolve_right h.1
  right;intro x hx;apply hx _ pg;rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  have h:=rc _ (fiber.closed.1 _ hu);exact (mul_eq_zero.mp (h.2.trans (r _ hu))).resolve_right h.1

end EAC.ResultI.Toric16
end
