import IU1077Chambers
import IU1077ChartComparison
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
variable {G : Type} [Group G]

/-- Ordinary edge lists in the coset complex. No edge names are
identified except by equality of the actual oriented cosets. -/
inductive Travel (f : E →* G) : Node f → Node f → List (Dart f) → Prop
  | idle (u) : Travel f u u []
  | step (e s g) : Travel f (node f (start e s) g) (node f (stop e s) g) [dart f e s g]
  | chain {u v w p q} : Travel f u v p → Travel f v w q → Travel f u w (p++q)

/-- Homotopy relative to the two vertices. The generating geometric
moves are cancellation of opposite darts and crossing a triangle.
The indices enforce incidence even for insertion of a backtrack. -/
inductive Move (f : E →* G) :
    Node f → Node f → List (Dart f) → List (Dart f) → Prop
  | same {u v p} : Travel f u v p → Move f u v p p
  | symm {u v p q} : Move f u v p q → Move f u v q p
  | trans {u v p q r} : Move f u v p q → Move f u v q r → Move f u v p r
  | chain {u v w p q r t} : Move f u v p q → Move f v w r t → Move f u w (p++r) (q++t)
  | cancel (e s g) : Move f (node f (start e s) g) (node f (start e s) g)
      [dart f e s g,dart f e (!s) g] []
  | face (i g) : Move f (node f .a g) (node f (.c i) g)
      [dart f .ab true g,dart f (.bc i) true g] [dart f (.ac i) true g]

theorem Move.valid {f : E →* G} {u v p q} (h : Move f u v p q) :
    Travel f u v p ∧ Travel f u v q := by
  induction h with
  | same h => exact ⟨h,h⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ip iq => exact ⟨ip.1,iq.2⟩
  | chain _ _ ip iq => exact ⟨.chain ip.1 iq.1,.chain ip.2 iq.2⟩
  | cancel e s g =>
    cases s
    · exact ⟨Travel.chain (.step e false g) (.step e true g),.idle _⟩
    exact ⟨Travel.chain (.step e true g) (.step e false g),.idle _⟩
  | face i g =>
    exact ⟨Travel.chain (.step .ab true g) (.step (.bc i) true g),.step (.ac i) true g⟩

open Route
variable (f : E →* G) {u v w : V}

/-- Forget all vertex rechartings and retain just the edge list. -/
def trace : {u v : V} → G → Route u v → List (Dart f)
  | _,_,_, .stay _ | _,_,_, .change _ _ => []
  | _,_,g, .go e => [dart f e true g]
  | _,_,g, .back e => [dart f e false g]
  | _,_,g, .join p q => trace g p ++ trace (g*f p.weight) q

theorem travel_trace (p : Route u v) (g : G) :
    Travel f (node f u g) (node f v (g*f p.weight)) (trace f g p) := by
  induction p generalizing g with
  | stay v => simp only [weight,map_one,mul_one,trace]; exact .idle _
  | change v h => rw [weight,rechart,trace]; exact .idle _
  | go e => simp only [weight,map_one,mul_one,trace]; exact .step e true g
  | back e => simp only [weight,map_one,mul_one,trace]; exact .step e false g
  | join p q ip iq =>
    rw [weight,map_mul,← mul_assoc,trace]
    exact .chain (ip _) (iq _)

def Encodes (u v : V) (g h : G) (r : List (Dart f)) :=
  ∃ p : Route u v, g*f p.weight = h ∧ trace f g p = r

theorem concatenate {a b c : G} {r t : List (Dart f)}
    (p : Encodes f u v a b r) (q : Encodes f v w b c t) :
    Encodes f u w a c (r++t) := by
  obtain ⟨p,hp,rfl⟩ := p
  obtain ⟨q,hq,rfl⟩ := q
  exact ⟨join p q,by rw [weight,map_mul,← mul_assoc,hp,hq],by rw [trace,hp]⟩

theorem same_vertex {a b : G} (he : node f u a = node f v b) :
    Encodes f u v a b [] := by
  have e : u = v := congrArg Sigma.fst he
  subst v
  obtain ⟨x,hx⟩ := frames f he
  exact ⟨change u x,hx,rfl⟩

theorem enc_step (e : Edge) (s : Bool) (g : G) :
    Encodes f (start e s) (stop e s) g g [dart f e s g] := by
  cases s
  · exact ⟨back e,by change g * f 1 = g; rw [map_one,mul_one],rfl⟩
  exact ⟨go e,by change g * f 1 = g; rw [map_one,mul_one],rfl⟩

theorem encode_aux {U W : Node f} {r : List (Dart f)} (h : Travel f U W r)
    (v w : V) (a b : G) (ha : node f v a = U) (hb : node f w b = W) :
    Encodes f v w a b r := by
  induction h generalizing v w a b with
  | idle => exact same_vertex f (ha.trans hb.symm)
  | step e s g =>
    exact concatenate f (same_vertex f ha) (concatenate f (enc_step f e s g) (same_vertex f hb.symm))
  | @chain U V W p q _ _ ip iq =>
    obtain ⟨j,c,rfl⟩ := every_node f V
    exact concatenate f (ip v j a c ha rfl) (iq j w c b rfl hb)

theorem encode {a b : G} {r : List (Dart f)}
    (h : Travel f (node f u a) (node f v b) r) : Encodes f u v a b r :=
  encode_aux f h u v a b rfl rfl

end Incidence

end
end IU1077.Cap.Development
