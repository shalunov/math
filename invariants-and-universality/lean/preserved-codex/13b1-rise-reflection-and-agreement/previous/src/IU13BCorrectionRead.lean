import IU13BCorrectionCell

namespace IU13B.ModelBT.Wadge.Projective.Columns
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
variable {M : ZFCModel.{0}}
  {A D H K T B P R S W U V X Y F t c f e a b x y i j k m n p q u v z : M.obj}
set_option maxHeartbeats 900000

theorem certified (r : Index M A D T K e c f) (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (hi : M.mem i M.omega) (hy : real M y) (ma : M.Map a M.omega M.omega)
    (h : ∀ n, M.mem n M.omega → Test M A c f (M.app e i) y a n) :
    M.atPair A (M.app e i) y := by
  obtain ⟨F,v,w⟩ := family r a (M.app e i)
  have one (j) (hj : M.mem j M.omega) : ∃ U, Cell M c f a j U := by
    have l := (M.mem_succ j j).mpr (.inr rfl)
    obtain ⟨U,_,_,b,_⟩ := h _ (M.laws.infinity.1.2 _ hj) j j l l
    exact ⟨U,b⟩
  have hz := M.laws.infinity.1.1
  have link : Linked M (M.power M.omega) F := by
    obtain ⟨U,u⟩ := one _ hz
    obtain ⟨V,t,_⟩ := w _ _ hz u
    refine ⟨⟨V,t⟩,fun _ q => (v _ q).1,?_⟩
    intro B C hb hc
    obtain ⟨_,j,L,hj,l,t⟩ := v _ hb
    obtain ⟨_,k,N,hk,g,s⟩ := v _ hc
    obtain ⟨n,hn,b,d⟩ := two_lengths (M.laws.infinity.1.2 _ hj) (M.laws.infinity.1.2 _ hk)
    obtain ⟨_,_,z,lj,gk,p,q,u,_⟩ := h n hn j k
      (b _ ((M.mem_succ j j).mpr (.inr rfl))) (d _ ((M.mem_succ k k).mpr (.inr rfl)))
    obtain rfl := cell_unique r ma l lj
    obtain rfl := cell_unique r ma g gk
    exact ⟨z,(t _).mpr ⟨p,u⟩,(s _).mpr ⟨q,u⟩⟩
  have hits : Hits M K F := by
    intro C hC
    obtain ⟨j,hj,rfl⟩ := r.allCovers C hC
    obtain ⟨U,u⟩ := one _ hj
    obtain ⟨V,q,p⟩ := w _ _ hj u
    obtain ⟨_,W,_,_,g,t⟩ := u
    exact ⟨V,U,q,by rwa [map_at r.list g],fun _ k => ((p _).mp k).1⟩
  obtain ⟨V,hV,p⟩ := r.read i hi F y link hits hy (by
    intro V O m t q
    obtain ⟨_,j,U,hj,u,b⟩ := v _ m
    obtain ⟨k,hk,z⟩ := ((top O).mp t).2 _ q
    obtain ⟨n,hn,l,d⟩ := two_lengths (M.laws.infinity.1.2 _ hj) hk
    have jn := l _ ((M.mem_succ j j).mpr (.inr rfl))
    obtain ⟨_,_,y',p,_,g,_,b',s⟩ := h n hn j j jn jn
    obtain rfl := cell_unique r ma u p
    have m' := (b _).mpr ⟨g,b'⟩
    exact ⟨_,m',z _ (link.2.1 V m _ m') (s.restrict d)⟩)
  obtain ⟨z,hz,_⟩ := link.2.2 V V hV hV
  obtain ⟨_,_,_,_,_,b⟩ := v _ hV
  exact (p _ hz).mp ((b _).mp hz).2

theorem same_all (hx : real M x) (hy : real M y)
    (s : ∀ n, M.mem n M.omega → same M n x y) : x = y := by
  apply M.laws.ext
  intro i
  by_cases hi : M.mem i M.omega
  · exact s _ (M.laws.infinity.1.2 _ hi) _ ((M.mem_succ i i).mpr (.inr rfl))
  exact iff_of_false (fun v => hi ((M.laws.power_spec _ _).mp hx i v))
    (fun v => hi ((M.laws.power_spec _ _).mp hy i v))

theorem const_challenge (hn : M.mem n M.omega) :
    ∃ b, M.Map b M.omega M.omega ∧ M.app b M.empty = n := by
  obtain ⟨R,t⟩ := M.relate M.omega M.omega (M.env n) (fun s => s 1 = s 2) (by int16410)
  obtain ⟨b,m,g⟩ := select t (fun _ _ => ⟨n,hn,rfl⟩)
  exact ⟨_,m,g _ M.laws.infinity.1.1⟩

end IU13B.ModelBT.Wadge.Projective.Columns
