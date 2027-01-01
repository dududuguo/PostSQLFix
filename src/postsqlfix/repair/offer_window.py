"""Whether a statically screened offer has room to finish (Window.fits)."""

from dataclasses import dataclass


@dataclass(frozen=True)
class OfferWindow:
    depth: int
    global_left: int | None
    local_left: int

    @property
    def open(self):
        return self.depth > 0 and self.global_left != 0 and self.local_left > 0

    @property
    def last(self):
        # A commit resets local_left. It does not reset the global budget
        # or the maximum number of committed transitions.
        return self.depth == 1 or self.global_left == 1

    def fits(self, passed, remaining):
        return self.open and passed and (not self.last or remaining == 0)
