import IU8101FailedFamily

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {P : M.obj → Prop}

def Witness (M : Model.{u}) (X Dm C W O L : M.obj) (P : M.obj → Prop) :=
  GDelta M X Dm W O ∧ BoxTable M X Dm O L ∧
    (∀ x, M.mem x (Part M X M.omega) → M.mem x W → P x) ∧
    Meager M X Dm C M.omega (fun z => P z ∧ ¬ M.mem z W)

def Layer (M : Model.{u}) (U G : M.obj) (n : N M) (x : M.obj) :=
  M.mem x U ∧ ∀ i : N M, i < n → ¬ M.mem x (read M G i.v)

theorem layerD (U G : M.obj) {n : Γ → N M} {x : Γ → M.obj} (u : Num A n) (v : V A x) :
    D A (fun t => Layer M U G (n t) (x t)) := by
  unfold Layer
  fd

theorem layer_open {B : ProductSpace M} {G : M.obj} (p : B.Valid)
    (a : B.Open (fun x => M.mem x U)) (b : ∀ i : N M, B.Open (fun x => ¬ M.mem x (read M G i.v)))
    (n : N M) : B.Open (Layer M U G n) := by
  apply D.ind (r:=fun i => B.Open (Layer M U G i)) _ _ _ n
  · unfold ProductSpace.Open
    repeat' first | with_reducible apply layerD | with_reducible apply nearD | fo2
  · intro x hx h
    obtain ⟨k,e⟩ := a _ hx h.1
    exact ⟨k,fun y hy t => ⟨e y hy t,fun j l => (lt0 j l).elim⟩⟩
  intro i ih
  have w : Layer M U G (S i) = (fun z => Layer M U G i z ∧ ¬ M.mem z (read M G i.v)) := by
    funext z
    apply propext
    exact ⟨fun l => ⟨⟨l.1,fun j t => l.2 j (ltS.mpr (.inr t))⟩,l.2 i (next i)⟩,
      fun l => ⟨l.1.1,fun j t => by
        rcases ltS.mp t with rfl|t
        · exact l.2
        exact l.1.2 j t⟩⟩
  rw [w]
  exact ih.inter (b i) p

theorem witness (ad : AD M) (p : Codes M X Dm C R)
    (d : Definable (M:=M) P) (t : (full M X Dm C).BP P) :
    ∃ W O L, Witness M X Dm C W O L P := by
  let B := full M X Dm C
  have v : B.Valid := ⟨fun _ h => h,_,p⟩
  obtain ⟨U,_,a,e⟩ := t.approximate v ad d
  obtain ⟨G,onG,g,r⟩ := (small_cover v).mp e
  let F := fun z => cut B.chart (Layer M U G (asN M z))
  have k : V (base M) F := cutV B.chart (T:=fun z => Layer M U G (asN M z))
    (layerD _ _ (Num.norm (V.root M)).up.up (V.last _))
  obtain ⟨o,w⟩ := tab_spec M.omega k
  let L := tab M M.omega F
  have b (i : N M) (x) (hx : M.mem x B.Y) : M.mem x (read M L i.v) ↔ Layer M U G i x := by
    unfold L
    rw [w _ i.ok]
    unfold F
    rw [asN_v]
    exact cut_iff B.chart (layerD _ _ (Num.const _) (V.root M)) ⟨x,hx⟩
  obtain ⟨W,m⟩ := sep B.Y (D.allN (r:=fun z (i : N M) => M.mem z (read M L i.v))
    ((V.root M).up.mem ((V.const L).rd (Num.norm (V.last _)).v)))
  have l : GDelta M X Dm W L := by
    refine ⟨o,fun n => ?_,fun n j h x hx u => ?_,fun x hx => (m x).trans (and_iff_right hx)⟩
    · intro x h
      obtain ⟨j,f⟩ := layer_open v a (fun i => (g i).2.1) n _ x.property ((b _ _ x.property).mp h)
      exact ⟨j,fun y hy => (b _ _ y.property).mpr (f _ y.property hy)⟩
    have f := (b j _ hx).mp u
    exact (b n _ hx).mpr ⟨f.1,fun i e => f.2 i (tll e h)⟩
  obtain ⟨T,s⟩ := l.table p
  have c : B.Small (fun z => ∃ i : N M, M.mem z (read M G i.v)) :=
    (small_cover v).mpr ⟨G,onG,g,fun _ _ h => h⟩
  refine ⟨W,L,T,l,s,fun x hx u => ?_,?_⟩
  · have j := (m _).mp u
    have i := ((b 0 x hx).mp (j.2 0)).1
    apply byContradiction
    intro h
    obtain ⟨n,f⟩ := r x hx (fun z => h (z.mpr i))
    exact ((b _ x hx).mp (j.2 (S n))).2 n (next _) f
  apply (e.union c).mono
  rintro x hx ⟨u,h⟩
  by_cases w : M.mem x U
  · right
    apply byContradiction
    intro z
    exact h ((m x).mpr ⟨hx,fun i => (b i _ hx).mpr ⟨w,fun j _ f => z ⟨j,f⟩⟩⟩)
  exact .inl (fun z => w (z.mp u))
end Category
end IU8101.FO
