import CrossFailure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

/-- The requested direction of the independent countable-tree comparison.
Only a finite graph with the two explicit shorter-hand tests is transferred.
The model, decoder, chosen generic, roster and fixed graph are shared. -/
def PacketReflection (e : Inclusion M V) (A : Stock M) (B : Stock V)
    (N : M.obj) (g : Generic (first M) G) :=
  ∀ π f d r D R I X W a U Z, Book M A.Q π f → Decoder M A.Q π f d →
    Original g A π f d r D R U Z → a ∈ G → Settled A N d r D R I X W a →
    Failure B (e.j a) (e.j D) → Failure A a D

theorem predense [Countable M.obj] (e : Inclusion M V) (B : Stock V)
    (name : EdgeName A N) (g : Generic (first M) G) (h : Generic (first V) H)
    (tr : Trace e G H) (reflect : PacketReflection e A B N g)
    {U : (Ext g).obj} (m : MaxByInclusion (refresh A g) (g.name N) U) :
    ∃ D, M.sub D A.Q ∧ Count M D ∧ (emb g).j D = U ∧
      ∀ x, (successor B h).valid x → ∃ y, (Ext h).mem y ((emb h).j (e.j D)) ∧
        Bound (W := Ext h) (successor B h) x y := by
  obtain ⟨π,f,d,b,c,s⟩ := maximality_and_labels A name
  obtain ⟨p,hp⟩ := g.nonempty
  obtain ⟨⟨Z,z⟩,k⟩ := s G g p hp U m
  obtain ⟨r,D,R,a₀,I,X,W,a,o,_,_,_,ha,_,_,fixed,_⟩ := k Z z
  have sub : V.sub (e.j D) B.Q := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := (e.members _ _).mp ht
    exact carrier_up e B (o.sub _ hq)
  have no : ¬ Failure B (e.j a) (e.j D) :=
    fun u => absent name g o fixed (reflect _ _ _ _ _ _ _ _ _ _ _ _ b c o ha fixed u)
  exact ⟨D,o.sub,o.count,o.set_image,coverage h ((tr _ (g.valid _ ha)).mpr ha) sub no⟩

end IU13B2.Dyadic.Cross
