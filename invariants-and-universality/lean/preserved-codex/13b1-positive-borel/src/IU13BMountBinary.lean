import IU13BMountProduct
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {κ f g S Q : M.obj}

def TestPair (M : ZFCModel.{0}) (b : Bool) (X W z : M.obj) :=
  ∃ f, M.mem f X ∧ ∃ g, M.mem g X ∧ OrderedIn M X W f g ∧
    ∃ i, M.mem i X ∧ ∃ k, M.mem k X ∧ ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧
      graphIn M X f i u ∧ graphIn M X g k v ∧ OrderedIn M X z i k ∧ testAt M b u v

theorem testPair_adm (M : ZFCModel.{0}) (b : Bool) :
    Adm M (fun Z s => TestPair M b Z (s 2) (s 4)) := by
  have p := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have f := graphIn_adm M 0 3 6 (by decide) (by decide) (by decide)
  have g := graphIn_adm M 1 5 7 (by decide) (by decide) (by decide)
  have o := ordered_test M 4 3 5 (by decide) (by decide) (by decide)
  have t : Adm M (fun _ s => testAt M b (s 6) (s 7)) := by
    cases b
    · exact member M 6 7
    exact equal M 6 7
  exact (((p.and (((((f.and (g.and (o.and t))).some 7).some 6).some 5).some 3)).some 1).some 0)

theorem Local.binary (h : Local M Q) (k : M.mem κ Q) (u : M.mem f Q) (v : M.mem g Q)
    {b : Bool} (t : ShortBinaryTest M f g S b)
    (sub : ∀ i j, M.atPair S i j → M.mem i κ ∧ M.mem j κ) : M.mem S Q := by
  obtain ⟨I,iq,p⟩ := h.square k
  have fg := h.ordered u v
  obtain ⟨U,uq,r⟩ := h.sep iq fg (TestPair M b) (testPair_adm M b)
  have args {a i x} (aq : M.mem a Q) (e : M.atPair a i x) : M.mem i Q ∧ M.mem x Q := by
    have w := h.trans _ (h.trans _ aq _ e) (M.pair i x) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact ⟨h.trans _ w _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),edge_mem h.trans aq e⟩
  have eq : S = U := by
    apply M.laws.ext
    intro z
    rw [r]
    constructor
    · intro zs
      obtain ⟨i,j,x,y,e,d,rfl,a⟩ := (t _).mp zs
      obtain ⟨ki,kj⟩ := sub i j zs
      obtain ⟨i',x'⟩ := args u e
      obtain ⟨j',y'⟩ := args v d
      exact ⟨(p _).mpr ⟨_,_,ki,kj,rfl⟩,f,u,g,v,(ordered_in_iff h.trans fg u v).mpr rfl,
        i,i',j,j',x,x',y,y',(graphIn_iff h.trans u i' x').mpr e,(graphIn_iff h.trans v j' y').mpr d,
        (ordered_in_iff h.trans (h.ordered i' j') i' j').mpr rfl,a⟩
    rintro ⟨zi,_,fq,_,gq,c,i,ix,j,jx,x,xx,y,yx,m,n,o,a⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans fg fq gq).mp c)
    exact (t _).mpr ⟨i,j,x,y,(graphIn_iff h.trans fq ix xx).mp m,(graphIn_iff h.trans gq jx yx).mp n,
      (ordered_in_iff h.trans (h.trans _ iq _ zi) ix jx).mp o,a⟩
  exact eq.symm ▸ uq
end IU13B1.Neeman
