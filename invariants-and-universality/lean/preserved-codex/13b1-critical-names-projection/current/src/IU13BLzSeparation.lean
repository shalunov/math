import IU13BLzGraph

/-! The two inseparable chains would force opposite decisions at the
same point of the same graph. The contradiction gives a Borel separator
for a set and its complement, hence the set itself. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b P T g f A V X F K x : M.obj}

def Settles (M : ZFCModel.{u}) (X t f A K : M.obj) : Prop :=
  ∀ F D J, Side M X D J F → Hits M K F → ∀ x, M.mem x X →
    Vertical M t F f x (M.app f x) →
      ∃ E, M.mem E F ∧ ∀ z, M.mem z E → (M.mem z A ↔ M.mem x A)

theorem separate_on_graph (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (h : BorelSquare M P t f) (a : M.sub A L.X)
    (c : Book M M.omega L.X K) (d : Settles M L.X t f A K) : M.mem A b := by
  obtain ⟨I,i,j⟩ := cluster_on_graph l top hp hf h
  obtain ⟨J,u,v⟩ := x_bound l
  obtain ⟨Y,k,p,q⟩ := join_books i u
  obtain ⟨Z,w,r,n⟩ := join_books k c
  obtain ⟨B,hb⟩ := difference (M := M) L.X A
  have bad_of : Apart M b A B → M.mem A b := by
    rintro ⟨W,m,y,z⟩
    have e : W = A := M.laws.ext _ _ fun x =>
      ⟨fun hx => Classical.byContradiction fun f' =>
        z _ ((hb _).mpr ⟨s.sigma.sets W m x hx,f'⟩) hx,y x⟩
    exact e ▸ m
  apply bad_of
  apply Classical.byContradiction
  intro bad
  obtain ⟨U,V,fst,snd,not_sep⟩ := fusion s.sigma a (fun _ b' => ((hb _).mp b').1) bad w
  obtain ⟨lo,hi⟩ := v U fst.link (hit_sub (hit_sub fst.meet r) q)
  obtain ⟨x',hx,xu,xv⟩ := shared_limit l top s fst snd not_sep lo hi
  have val (E D) (side : Side M L.X D Z E) (cl : LimitAt M t E x') :
      ∃ R, M.mem R E ∧ ∀ z, M.mem z R → (M.mem z A ↔ M.mem x' A) :=
    d E D Z side (hit_sub side.meet n) _ hx
      (j E D Z side (hit_sub (hit_sub side.meet r) p) _ hx cl)
  obtain ⟨C,m,H⟩ := val U A fst xu
  obtain ⟨D,o,G⟩ := val V B snd xv
  obtain ⟨y,cy,ay⟩ := fst.link.2.2 C A m fst.start
  obtain ⟨z,dz,bz⟩ := snd.link.2.2 D B o snd.start
  exact ((hb z).mp bz).2 ((G _ dz).mpr ((H _ cy).mp ay))

theorem graph_inverse_image (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (h : BorelSquare M P t f) (v : M.mem V b) :
    ∃ A, M.mem A b ∧ Pre M L.X f V A := by
  obtain ⟨K,k,w⟩ := line_detect l top s hf v
  obtain ⟨A,a,j⟩ := inverse_set (M := M) f L.X V
  have p : Pre M L.X f V A := fun x =>
    ⟨fun m => ⟨a _ m,(inv_iff hf (a _ m)).mp ((j x (a _ m)).mp m)⟩,
      fun m => (j x m.1).mpr ((inv_iff hf m.1).mpr m.2)⟩
  refine ⟨A,separate_on_graph l top s hp hf h a k ?_,p⟩
  intro F D J chain hit x hx z
  obtain ⟨E,m,q⟩ := w _ _ chain.link hit (hf.2 _ hx).1 (value_cluster l top hf hx z)
  refine ⟨E,m,fun y hy => ?_⟩
  rw [j y (chain.link.2.1 _ m _ hy),q y hy]
  exact ⟨fun r => (p x).mpr ⟨hx,r⟩,fun r => ((p x).mp r).2⟩

/-- Projection to the first coordinate of a Borel part of a Borel total
graph. The projection is injective because f is single-valued. -/
theorem graph_projection (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (h : BorelSquare M P t f) (v : BorelSquare M P t V) (sub : M.sub V f) :
    ∃ A, M.mem A b ∧ ∀ x, M.mem x A ↔ ∃ y, M.atPair V x y := by
  obtain ⟨T,tp⟩ := square_topology M P t
  obtain ⟨g,hg,m⟩ := graph_map (L := L) hp hf
  obtain ⟨K,k,w⟩ := graph_detect l top hp tp hg v
  obtain ⟨A,a,j⟩ := inverse_set (M := M) g L.X V
  refine ⟨A,separate_on_graph l top s hp hf h a k ?_,?_⟩
  · intro F D J side hit x hx z
    obtain ⟨E,u,q⟩ := w _ _ side.link hit ((hp _).mpr ⟨x,_,hx,(hf.2 _ hx).1,rfl⟩)
      (pair_cluster tp side z m)
    refine ⟨E,u,fun y hy => ?_⟩
    rw [j y (side.link.2.1 _ u _ hy),q y hy,j x hx,inv_iff hg hx,map_at hg (m x hx)]
  · intro x
    constructor
    · intro hx
      have z := a x hx
      have eq := (inv_iff hg z).mp ((j x z).mp hx)
      rw [map_at hg (m x z)] at eq
      exact ⟨_,eq⟩
    · rintro ⟨y,u⟩
      have hit : M.atPair f x y := sub _ u
      have hx := (pair_domain hf hit).1
      rw [j _ hx,inv_iff hg hx,map_at hg (m _ hx),map_at hf hit]
      exact u

end IU13B.ModelBT.Line.Lz
