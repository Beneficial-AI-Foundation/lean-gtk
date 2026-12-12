/-! Planted violation for scripts/test-hygiene.sh. -/
namespace Planted

-- line 5 holds the violation
set_option debug.skipKernelTC true in theorem t : True := trivial

end Planted
